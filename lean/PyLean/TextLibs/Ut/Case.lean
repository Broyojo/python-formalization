import PyLean.TextLibs.Ut.Parts

/-! Lib/unittest/case.py: how a TestCase is made, and its small methods (:383-566, 599-654, 746-772), FunctionTestCase and _SubTest (:1561-1652), with their laws. `c` is the name of the class of self, for any class. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def sf (c : T) (n : String) : M V := fieldM "self" c n
def Self {β : Type} (s : S) (c : T) (n : String) (y : R β) (K : V → Prop) : Prop := Field s "self" c n y K
theorem self_iff {β : Type} {s : S} {n c} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Self s c n y K ↔ y = Then (sf c n w s) k := field_iff h
macro "utc" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, set_run, setIn_run, newM_run, puts, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' first | with_reducible refine self_iff fun _ => ?_ | ut1))

/-! ### _OrderedChainMap.__iter__ (:383-390): the keys of the maps, one map behind the other, each key once -/
def chainKeys : List V → List V → List V
  | _, [] => []
  | seen, k :: l => if seen.any (keyEq k) = true then chainKeys seen l else k :: chainKeys (seen ++ [k]) l
def chainIter (maps : List (List V)) : List V := chainKeys [] maps.flatten
/-- r has the keys of l that are equal to none before, in the order of l; seen are those before l. -/
inductive Firsts : List V → List V → List V → Prop
  | nil {seen} : Firsts seen [] []
  | again {seen k l r} : (∃ x ∈ seen, KeyEq k x) → Firsts seen l r → Firsts seen (k :: l) r
  | first {seen k l r} : (¬∃ x ∈ seen, KeyEq k x) → Firsts (seen ++ [k]) l r → Firsts seen (k :: l) (k :: r)
theorem same_v {a b : V} : Same a b ↔ sameV a b = true := (same_iff a b).trans ⟨fun q => q.elim id fun q => q ▸ sameV_refl a, .inl⟩
theorem any_same {k : V} {seen : List V} : (∃ x ∈ seen, KeyEq k x) ↔ seen.any (keyEq k) = true := by simp only [keyEq_iff, List.any_eq_true]
theorem firsts_iff {l r} : ∀ {seen}, Firsts seen l r ↔ r = chainKeys seen l := by
  induction l generalizing r with
  | nil => exact fun {_} => ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .nil)⟩
  | cons k l ih =>
    intro seen; unfold chainKeys
    by_cases q : ∃ x ∈ seen, KeyEq k x
    · rw [if_pos (any_same.1 q)]; exact ⟨fun h => (by cases h with | again _ h => exact ih.1 h | first p _ => exact absurd q p), fun h => .again q (ih.2 h)⟩
    · rw [if_neg fun p => q (any_same.2 p)]; exact ⟨fun h => (by cases h with | again p _ => exact absurd p q | first _ h => rw [ih.1 h]), fun h => (by subst h; exact .first q (ih.2 rfl))⟩

/-- `a != b` -/
def neM (a b : V) : M V := if plain a = true ∧ plain b = true then return .bool (!sameV a b) else call "!=" [a, b]
def NotSame {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain a = true ∧ plain b = true → (Same a b → K (.bool false) s) ∧ (¬Same a b → K (.bool true) s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "!=" [a, b] s) y K)
theorem notSame_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotSame a b w s y K ↔ y = Then (neM a b w s) k := by
  unfold NotSame neM; rw [ite_run, then_ite]; refine if_iff ?_ (on_iff h)
  rw [same_v, pure_run, then_ok]
  cases sameV a b with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩

/-! ### Making a test (:436-487) -/
def initSubclass (args : List V) (kw : Names) : M V := do
  let l ← newM 0 .nil
  puts [(cs "cls._classSetupFailed", .bool false), (cs "cls._class_cleanups", l)]
  let _ ← call "super().__init_subclass__" args kw
  return .none
def InitSubclassAt (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init_subclass__" args (s.put [(cs "cls._classSetupFailed", .bool false), (cs "cls._class_cleanups", newV s 0 .nil)]) kw) y fun _ s => y = (.ok .none, s)
theorem initSubclass_iff {a k w s y} : InitSubclassAt a k w s y ↔ y = initSubclass a k w s := by unfold initSubclass InitSubclassAt; ut
/-- The table that `__init__` asks for -/
def equalityFuncs : List (String × String) := [("dict", "assertDictEqual"), ("list", "assertListEqual"), ("tuple", "assertTupleEqual"), ("set", "assertSetEqual"), ("frozenset", "assertSetEqual"), ("str", "assertMultiLineEqual")]
def register : List (String × String) → M V
  | [] => return .none
  | (t, f) :: l => do let _ ← call "self.addTypeEqualityFunc" [cls t, st f]; register l
def valueX (t : T) : X := builtinX "ValueError" [] t
/-- `try: a = m except c: ...`: none stands for the exception. -/
def tryO {α : Type} (m : M α) (c : List String) : M (Option α) := tryX (do return some (← m)) c fun _ => return none
theorem tryO_run {α β : Type} {m : M α} {c w s} {k : Option α → S → R β} : Then (tryO m c w s) k = Else (m w s) c (fun _ s => k none s) fun a s => k (some a) s := by
  unfold tryO; rw [try_run, bind_run]; unfold Else; rcases m w s with ⟨e | _, _⟩
  · simp only [then_error]; split <;> rfl
  · rfl
def caseInitU (c : T) (name : V) : M V := do
  puts [(cs "self._testMethodName", name), (cs "self._outcome", .none), (cs "self._testMethodDoc", st "No test")]
  let m ← tryO (readA' name) ["AttributeError"]
  let _ ← (match m with
    | some m => do set "self._testMethodDoc" (← readA m "__doc__"); return .none
    | none => do
      if (← truthM (← neM name (st "runTest"))) = true then do
        let k ← strM (.meth c)
        let n ← strM name
        raise (valueX (cs "no such test method in " ++ (k ++ (cs ": " ++ n))))
      else return .none : M V)
  let l ← newM 0 .nil
  let d ← newM 1 (.dict .nil)
  puts [(cs "self._cleanups", l), (cs "self._subtest", .none), (cs "self._type_equality_funcs", d)]
  register equalityFuncs
where readA' (name : V) : M V := call "getattr" [me, name]
def caseInitUA (c : T) (name : Option V) : M V := caseInitU c (dflt name (st "runTest"))
/-- Each of the pairs is registered, one after the other. -/
def Registers (w : World) (y : R V) : List (String × String) → S → Prop
  | [], s => y = (.ok .none, s)
  | (t, f) :: l, s => On (w.ask "self.addTypeEqualityFunc" [.meth (cs t), .str (cs f)] s) y fun _ s => Registers w y l s
theorem registers_iff {w y} : ∀ l s, Registers w y l s ↔ y = register l w s
  | [], _ => Iff.rfl
  | (_, _) :: l, _ => on_iff fun _ s => registers_iff l s
def CaseInitUAt (c : T) (name : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (s : S) : Prop := Registers w y [("dict", "assertDictEqual"), ("list", "assertListEqual"), ("tuple", "assertTupleEqual"), ("set", "assertSetEqual"), ("frozenset", "assertSetEqual"), ("str", "assertMultiLineEqual")]
    (s.put [(cs "self._cleanups", newV s 0 .nil), (cs "self._subtest", .none), (cs "self._type_equality_funcs", newV s 1 (.dict .nil))])
  Or (w.ask "getattr" [.meth (cs "self"), name] (s.put [(cs "self._testMethodName", name), (cs "self._outcome", .none), (cs "self._testMethodDoc", .str (cs "No test"))])) ["AttributeError"] y
    (fun _ s => NotSame name (.str (cs "runTest")) w s y fun b s => Truth b w s y fun b s => (¬b = true → Rest s) ∧ (b = true → Str (.meth c) w s y fun k s => Str name w s y fun n s => y = (.error (builtinX "ValueError" [] (cs "no such test method in " ++ (k ++ (cs ": " ++ n)))), s)))
    fun m s => Read m "__doc__" w s y fun d s => Rest (s.put [(cs "self._testMethodDoc", d)])
theorem caseInitU_iff {c n w s y} : CaseInitUAt c n w s y ↔ y = caseInitU c n w s := by
  unfold caseInitU caseInitU.readA' CaseInitUAt; simp only [bind_run, puts, then_ok, tryO_run, then_else, pure_run, ask_run, then_then, ite_run, then_ite, raise_run, then_error, set_run, newM_run, st]
  exact or_iff (fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => and_comm.trans (if_iff (str_iff fun _ _ => str_iff fun _ _ => Iff.rfl) (registers_iff _ _))) fun _ _ => read_iff fun _ _ => registers_iff _ _
/-- The members of a dict, as pairs -/
def pairsOf (l : V) : List (V × V) := (l.members.getD []).filterMap fun v => match v with | .cons k (.cons v .nil) => some (k, v) | _ => none
def pairsV (l : List (V × V)) : V := V.list (l.map fun x => V.list [x.1, x.2])
def putItem (l : List (V × V)) (k v : V) : List (V × V) := if l.any (·.1 == k) = true then l.map fun (x : V × V) => if x.1 = k then (k, v) else x else l ++ [(k, v)]
def addTypeFunc (c : T) (typeobj f : V) : M V := do
  let d ← sf c "_type_equality_funcs"
  match inner d with
  | .dict l => do setIn "self._type_equality_funcs" (.dict (pairsV (putItem (pairsOf l) typeobj f))); return .none
  | _ => raise badShape
/-- m is l with v at k: k keeps its place, or comes last; the others are as they were. -/
def Placed (l m : List (V × V)) (k v : V) : Prop := ((∃ x ∈ l, x.1 = k) → m.length = l.length ∧ ∀ (i : Nat) (x : V × V), l[i]? = some x → (x.1 = k → m[i]? = some (k, v)) ∧ (¬x.1 = k → m[i]? = some x)) ∧ ((¬∃ x ∈ l, x.1 = k) → m = l ++ [(k, v)])
theorem placed_iff {l m : List (V × V)} {k v : V} : Placed l m k v ↔ m = putItem l k v := by
  unfold Placed putItem
  have e : (∃ x ∈ l, x.1 = k) ↔ l.any (·.1 == k) = true := by simp only [List.any_eq_true, beq_iff_eq]
  rw [e]; by_cases h : l.any (·.1 == k) = true
  · rw [if_pos h]
    refine ⟨fun q => ?_, fun q => ⟨fun _ => ?_, fun p => absurd h p⟩⟩
    · obtain ⟨h1, h2⟩ := q.1 h
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map]
      cases hi : l[i]? with
      | none => rw [Option.map_none, List.getElem?_eq_none_iff]; rw [List.getElem?_eq_none_iff] at hi; omega
      | some x => rw [Option.map_some]; by_cases p : x.1 = k
                  · rw [if_pos p]; exact (h2 i x hi).1 p
                  · rw [if_neg p]; exact (h2 i x hi).2 p
    · subst q; refine ⟨List.length_map _, fun i x hi => ⟨fun p => ?_, fun p => ?_⟩⟩
      · rw [List.getElem?_map, hi, Option.map_some, if_pos p]
      · rw [List.getElem?_map, hi, Option.map_some, if_neg p]
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun p => absurd p h, fun _ => q⟩⟩
def AddTypeFuncAt (c : T) (typeobj f : V) (s : S) (y : R V) : Prop := Self s c "_type_equality_funcs" y fun d => (∀ l, inner d = .dict l → ∀ m, Placed (pairsOf l) m typeobj f → y = (.ok .none, s.putIn (cs "self._type_equality_funcs") (.dict (pairsV m)))) ∧ ((∀ l, inner d ≠ .dict l) → y = (.error badShape, s))
theorem addTypeFunc_iff {c a b w s y} : AddTypeFuncAt c a b s y ↔ y = addTypeFunc c a b w s := by
  unfold addTypeFunc AddTypeFuncAt; simp only [bind_run]
  refine self_iff fun d => ?_
  have other : ∀ d : V, (∀ l, d ≠ .dict l) → (((∀ l, d = .dict l → ∀ m, Placed (pairsOf l) m a b → y = (.ok .none, s.putIn (cs "self._type_equality_funcs") (.dict (pairsV m)))) ∧ ((∀ l, d ≠ .dict l) → y = (.error badShape, s))) ↔ y = (.error badShape, s)) :=
    fun d h => ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩
  generalize inner d = d
  cases d with
  | dict l => exact ⟨fun q => q.1 l rfl _ (placed_iff.2 rfl), fun q => ⟨fun _ p _ hm => (by cases p; rw [placed_iff.1 hm]; exact q), fun p => absurd rfl (p l)⟩⟩
  | _ => exact other _ fun _ q => by cases q
/-! ### Cleanups (:489-514); `who` is self or cls. -/
def addCleanupTo (who : String) (lack : T → String → X) (c : T) (n : String) (f : V) (args : List V) (kw : Names) : M V := do
  let l ← listU (← heldM (who ++ "." ++ n) (lack c n))
  setIn (who ++ "." ++ n) (V.list (l ++ [triple f args kw]))
  return .none
def addCleanup (c : T) := addCleanupTo "self" noField c "_cleanups"
def addClassCleanup (c : T) := addCleanupTo "cls" noClassAttr c "_class_cleanups"
def AddCleanupAt (who : String) (lack : T → String → X) (n : String) (c : T) (f : V) (args : List V) (kw : Names) (s : S) (y : R V) : Prop := Held s (who ++ "." ++ n) (lack c n) y fun v => IsList v s y fun l => y = (.ok .none, s.putIn (cs (who ++ "." ++ n)) (V.list (l ++ [V.list [f, V.list args, dictV kw]])))
theorem addCleanupTo_iff {who lack c n a b k w s y} : AddCleanupAt who lack n c a b k s y ↔ y = addCleanupTo who lack c n a b k w s := by unfold addCleanupTo AddCleanupAt; simp only [bind_run, then_then]; exact held_iff fun _ => list_iff fun _ => Iff.rfl
def enterContextU (cm : V) : M V := call "_enter_context" [cm, cls "addCleanup"]
def enterClassContext (cm : V) : M V := call "_enter_context" [cm, cls "addClassCleanup"]

/-! ### Names and texts (:516-566) -/
def countTestCases : M V := return .int 1
def defaultTestResult : M V := call "result.TestResult"
def strip (t : T) : T := Pdb.rstrip (t.dropWhile UnicodeObj.isSpace)
def firstLine (t : T) : T := strip ((strip t).takeWhile (· ≠ 10))
def shortDescription (c : T) : M V := do
  match ← sf c "_testMethodDoc" with
  | .str t => if t = [] then return .none else return .str (firstLine t)
  | v => if v.tru = false then return .none else if plain v = true then raise (noAttrOf v "strip") else raise badShape
/-- r is t without the white space at both ends. -/
def Trim (t r : T) : Prop := ∃ a b, t = a ++ (r ++ b) ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c ∈ b, UnicodeObj.isSpace c = true) ∧ (∀ c, r.head? = some c → UnicodeObj.isSpace c = false) ∧ ∀ c, r.getLast? = some c → UnicodeObj.isSpace c = false
/-- l is what stands before the first line end of t. -/
def FirstOf (t l : T) : Prop := 10 ∉ l ∧ (t = l ∨ ∃ r, t = l ++ 10 :: r)
def ShortText (t r : T) : Prop := ∃ a l, Trim t a ∧ FirstOf a l ∧ Trim l r
theorem dropWhile_all {p : Nat → Bool} {a b : T} (h : ∀ c ∈ a, p c = true) : (a ++ b).dropWhile p = b.dropWhile p := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append, List.dropWhile_cons_of_pos (h x (by simp))]; exact ih fun c hc => h c (by simp [hc])
theorem dropWhile_none {p : Nat → Bool} {b : T} (h : ∀ c, b.head? = some c → p c = false) : b.dropWhile p = b := by
  cases b with
  | nil => rfl
  | cons x b => exact List.dropWhile_cons_of_neg (by rw [h x rfl]; decide)
theorem stripped_one {t r u : T} (h : Stripped t r) (g : Stripped t u) : r = u := by
  have k : ∀ {t r}, Stripped t r → r = (t.reverse.dropWhile UnicodeObj.isSpace).reverse := fun {t r} ⟨b, e, hb, hr⟩ => by
    subst e; rw [List.reverse_append, dropWhile_all (fun c hc => hb c (by simpa using hc)), dropWhile_none (by simpa using hr), List.reverse_reverse]
  rw [k h, k g]
theorem trim_iff {t r : T} : Trim t r ↔ r = strip t := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb, h1, h2⟩
    unfold strip; rw [dropWhile_all ha]
    cases r with
    | nil => rw [List.nil_append, show b.dropWhile UnicodeObj.isSpace = [] from (by have := dropWhile_all (b := []) hb; rwa [List.append_nil] at this)]; exact stripped_one (t := []) ⟨[], rfl, by simp, by simp⟩ (rstrip_stripped [])
    | cons x r => rw [dropWhile_none (by simpa using h1 x rfl)]; exact stripped_one ⟨b, rfl, hb, h2⟩ (rstrip_stripped _)
  · rintro rfl
    obtain ⟨b, e, hb, hr⟩ := rstrip_stripped (t.dropWhile UnicodeObj.isSpace)
    refine ⟨t.takeWhile UnicodeObj.isSpace, b, ?_, fun c hc => Pdb.mem_takeWhile hc, hb, fun c hc => ?_, hr⟩
    · unfold strip; rw [← e, List.takeWhile_append_dropWhile]
    · unfold strip at hc
      cases hd : t.dropWhile UnicodeObj.isSpace with
      | nil => rw [hd] at hc e; have := e.symm; rw [List.append_eq_nil_iff] at this; rw [this.1] at hc; cases hc
      | cons x l =>
        rw [hd] at hc e
        cases hx : Pdb.rstrip (x :: l) with
        | nil => rw [hx] at hc; cases hc
        | cons z m => rw [hx] at hc e; cases hc; rw [List.cons_append] at e; cases e; have := List.head?_dropWhile_not UnicodeObj.isSpace t; rw [hd] at this; simpa using this
theorem firstOf_iff {t l : T} : FirstOf t l ↔ l = t.takeWhile (· ≠ 10) := by
  constructor
  · rintro ⟨h, rfl | ⟨r, rfl⟩⟩
    · have := List.takeWhile_append_of_pos (p := (· ≠ 10)) (l₁ := t) (l₂ := []) (fun c hc => by simpa using fun q : c = 10 => h (q ▸ hc)); simpa using this.symm
    · rw [List.takeWhile_append_of_pos (fun c hc => by simpa using fun q : c = 10 => h (q ▸ hc))]; simp
  · rintro rfl
    refine ⟨fun h => by simpa using Pdb.mem_takeWhile h, ?_⟩
    cases hd : t.dropWhile (· ≠ 10) with
    | nil => left; have := List.takeWhile_append_dropWhile (p := (· ≠ 10)) (l := t); rw [hd, List.append_nil] at this; exact this.symm
    | cons x r =>
      right; have h := List.takeWhile_append_dropWhile (p := (· ≠ 10)) (l := t)
      have := List.head?_dropWhile_not (· ≠ 10) t; rw [hd] at this h; have : x = 10 := by simpa using this
      subst this; exact ⟨r, h.symm⟩
theorem shortText_iff {t r : T} : ShortText t r ↔ r = firstLine t := by
  unfold ShortText firstLine; simp only [trim_iff, firstOf_iff]; exact ⟨fun ⟨_, _, h1, h2, h3⟩ => by rw [h3, h2, h1], fun h => ⟨_, _, rfl, rfl, h⟩⟩
def ShortDescriptionAt (c : T) (s : S) (y : R V) : Prop := Self s c "_testMethodDoc" y fun d => (∀ t, d = .str t → (t = [] → y = (.ok .none, s)) ∧ (¬t = [] → ∃ r, ShortText t r ∧ y = (.ok (.str r), s))) ∧
  ((∀ t, d ≠ .str t) → (d.tru = false → y = (.ok .none, s)) ∧ (¬d.tru = false → (plain d = true → y = (.error (noAttrOf d "strip"), s)) ∧ (¬plain d = true → y = (.error badShape, s))))
theorem shortDescription_iff {c w s y} : ShortDescriptionAt c s y ↔ y = shortDescription c w s := by
  unfold shortDescription ShortDescriptionAt; simp only [bind_run]
  refine self_iff fun d => ?_
  have other : ∀ d : V, (∀ t, d ≠ .str t) → (((∀ t, d = .str t → (t = [] → y = (.ok .none, s)) ∧ (¬t = [] → ∃ r, ShortText t r ∧ y = (.ok (.str r), s))) ∧
      ((∀ t, d ≠ .str t) → (d.tru = false → y = (.ok .none, s)) ∧ (¬d.tru = false → (plain d = true → y = (.error (noAttrOf d "strip"), s)) ∧ (¬plain d = true → y = (.error badShape, s))))) ↔
      y = (if d.tru = false then return .none else if plain d = true then raise (noAttrOf d "strip") else raise badShape : M V) w s) := fun d h => by
    simp only [ite_run]; exact ⟨fun l => (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)).1 (l.2 h), fun l => ⟨fun _ q => absurd q (h _), fun _ => (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)).2 l⟩⟩
  cases d with
  | str t =>
    show _ ↔ y = (if t = [] then return .none else return .str (firstLine t) : M V) w s
    simp only [ite_run]; simp only [shortText_iff, exists_eq_left]
    exact ⟨fun l => (if_iff Iff.rfl Iff.rfl).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (if_iff Iff.rfl Iff.rfl).2 l), fun q => absurd rfl (q t)⟩⟩
  | _ => exact other _ fun _ q => by cases q
/-- `self.a == other.a and self.b == other.b and ...`: an answer of `==` that is an object is asked for its truth, but the last one is not. -/
def sameFields (c d : T) : List String → M V
  | [] => return .bool true
  | n :: l => do
    let r ← eqM (← fieldM "self" c n) (← fieldM "other" d n)
    if l = [] then return r else if (← truthM r) = true then sameFields c d l else return r
def SameFields (c d : T) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok (.bool true), s)
  | n :: l, s => Field s "self" c n y fun a => Field s "other" d n y fun b => Compared a b w s y fun r s =>
    (l = [] → y = (.ok r, s)) ∧ (¬l = [] → Truth r w s y fun t s => (t = true → SameFields c d w y l s) ∧ (¬t = true → y = (.ok r, s)))
theorem sameFields_iff {c d w y} : ∀ l s, SameFields c d w y l s ↔ y = sameFields c d l w s
  | [], _ => Iff.rfl
  | n :: l, s => by
    unfold sameFields; simp only [bind_run, ite_run]
    exact field_iff fun _ => field_iff fun _ => compared_iff fun _ _ => if_iff Iff.rfl (truth_iff fun _ _ => if_iff (sameFields_iff l _) Iff.rfl)
/-- `strclass(self.__class__)`. The compiler makes `"%s.%s" % (a, b)` to an f-string, so the text of a is made before b is looked up. -/
def className (c : T) : M V := call "strclass" [.meth c]
def caseIdU (c : T) : M V := do
  let k ← strM (← className c)
  let n ← strM (← sf c "_testMethodName")
  return .str (k ++ (cs "." ++ n))
def caseStr (c : T) : M V := do
  let n ← strM (← sf c "_testMethodName")
  let k ← strM (← className c)
  let m ← strM (← sf c "_testMethodName")
  return .str (n ++ (cs " (" ++ (k ++ (cs "." ++ (m ++ cs ")")))))
def caseReprU (c : T) : M V := do
  let k ← strM (← className c)
  let n ← strM (← sf c "_testMethodName")
  return .str (cs "<" ++ (k ++ (cs " testMethod=" ++ (n ++ cs ">"))))
def caseEqU (c : T) (same : Bool) : M V := if same = false then return notImpl else sameFields c c ["_testMethodName"]
def caseHashU (c : T) : M V := do call "hash" [V.list [.meth c, ← sf c "_testMethodName"]]
def CaseIdUAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "strclass" [.meth c] s) y fun k s => Str k w s y fun k s => Self s c "_testMethodName" y fun n => Str n w s y fun n s => y = (.ok (.str (k ++ (cs "." ++ n))), s)
def CaseStrAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_testMethodName" y fun n => Str n w s y fun n s => On (w.ask "strclass" [.meth c] s) y fun k s => Str k w s y fun k s => Self s c "_testMethodName" y fun m => Str m w s y fun m s => y = (.ok (.str (n ++ (cs " (" ++ (k ++ (cs "." ++ (m ++ cs ")")))))), s)
def CaseReprUAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "strclass" [.meth c] s) y fun k s => Str k w s y fun k s => Self s c "_testMethodName" y fun n => Str n w s y fun n s => y = (.ok (.str (cs "<" ++ (k ++ (cs " testMethod=" ++ (n ++ cs ">"))))), s)
def CaseHashUAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_testMethodName" y fun n => y = w.ask "hash" [V.list [.meth c, n]] s
theorem caseIdU_iff {c w s y} : CaseIdUAt c w s y ↔ y = caseIdU c w s := by unfold caseIdU CaseIdUAt className; utc
theorem caseStr_iff {c w s y} : CaseStrAt c w s y ↔ y = caseStr c w s := by unfold caseStr CaseStrAt className; utc
theorem caseReprU_iff {c w s y} : CaseReprUAt c w s y ↔ y = caseReprU c w s := by unfold caseReprU CaseReprUAt className; utc
theorem caseHashU_iff {c w s y} : CaseHashUAt c w s y ↔ y = caseHashU c w s := by unfold caseHashU CaseHashUAt; utc
def CaseEqUAt (c : T) (same : Bool) (w : World) (s : S) (y : R V) : Prop := (same = false → y = (.ok (.meth (cs "NotImplemented")), s)) ∧ (¬same = false → SameFields c c w y ["_testMethodName"] s)
theorem caseEqU_iff {c b w s y} : CaseEqUAt c b w s y ↔ y = caseEqU c b w s := by unfold caseEqU; rw [ite_run]; exact if_iff Iff.rfl (sameFields_iff _ _)

/-! ### Reports to a result (:599-654) -/
/-- `f = o.n`, where an AttributeError goes to h -/
def attrElse (o : V) (n : String) (h : M V) (k : V → M V) : M V := do
  let f ← tryO (readP o n) ["AttributeError"]
  match f with
  | none => h
  | some f => k f
def AttrElse (o : V) (n : String) (w : World) (s : S) (y : R V) (H : S → Prop) (K : V → S → Prop) : Prop := (plain o = true → H s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str (cs n)] s) ["AttributeError"] y (fun _ s => H s) K)
theorem attrElse_iff {o n w s y H K} {h : M V} {k : V → M V} (h1 : ∀ s, H s ↔ y = h w s) (h2 : ∀ v s, K v s ↔ y = k v w s) : AttrElse o n w s y H K ↔ y = attrElse o n h k w s := by
  unfold AttrElse attrElse readP; simp only [bind_run, tryO_run]
  by_cases q : plain o = true
  · rw [if_pos q]; exact ⟨fun l => (h1 s).1 (l.1 q), fun l => ⟨fun _ => (h1 s).2 l, fun p => absurd q p⟩⟩
  · rw [if_neg q]; exact ⟨fun l => (or_iff (fun _ s => h1 s) h2).1 (l.2 q), fun l => ⟨fun p => absurd p q, fun _ => (or_iff (fun _ s => h1 s) h2).2 l⟩⟩
def addExpectedFailure (result info : V) : M V := attrElse result "addExpectedFailure"
  (do let _ ← call "warnings.warn" [st "TestResult has no addExpectedFailure method, reporting as passes", cls "RuntimeWarning"]; let _ ← callV (← readP result "addSuccess") [me]; return .none)
  fun f => do let _ ← callV f [me, info]; return .none
def unexpectedX : X := builtinX "_UnexpectedSuccess" []
def addUnexpectedSuccess (result : V) : M V := attrElse result "addUnexpectedSuccess"
  (do let _ ← call "warnings.warn" [st "TestResult has no addUnexpectedSuccess method, reporting as failure", cls "RuntimeWarning"]; let _ ← callV (← readP result "addFailure") [me, excInfo unexpectedX]; return .none)
  fun f => do let _ ← callV f [me]; return .none
def addDuration (result elapsed : V) : M V := attrElse result "addDuration"
  (do let _ ← call "warnings.warn" [st "TestResult has no addDuration method", cls "RuntimeWarning"]; return .none)
  fun f => do let _ ← callV f [me, elapsed]; return .none
def AddExpectedFailureAt (result info : V) (w : World) (s : S) (y : R V) : Prop := AttrElse result "addExpectedFailure" w s y
  (fun s => On (w.ask "warnings.warn" [.str (cs "TestResult has no addExpectedFailure method, reporting as passes"), .meth (cs "RuntimeWarning")] s) y fun _ s => ReadP result "addSuccess" w s y fun f s => Called f [.meth (cs "self")] [] w s y fun _ s => y = (.ok .none, s))
  fun f s => Called f [.meth (cs "self"), info] [] w s y fun _ s => y = (.ok .none, s)
def AddUnexpectedSuccessAt (result : V) (w : World) (s : S) (y : R V) : Prop := AttrElse result "addUnexpectedSuccess" w s y
  (fun s => On (w.ask "warnings.warn" [.str (cs "TestResult has no addUnexpectedSuccess method, reporting as failure"), .meth (cs "RuntimeWarning")] s) y fun _ s => ReadP result "addFailure" w s y fun f s => Called f [.meth (cs "self"), excInfo (builtinX "_UnexpectedSuccess" [])] [] w s y fun _ s => y = (.ok .none, s))
  fun f s => Called f [.meth (cs "self")] [] w s y fun _ s => y = (.ok .none, s)
def AddDurationAt (result elapsed : V) (w : World) (s : S) (y : R V) : Prop := AttrElse result "addDuration" w s y
  (fun s => On (w.ask "warnings.warn" [.str (cs "TestResult has no addDuration method"), .meth (cs "RuntimeWarning")] s) y fun _ s => y = (.ok .none, s))
  fun f s => Called f [.meth (cs "self"), elapsed] [] w s y fun _ s => y = (.ok .none, s)
theorem addExpectedFailure_iff {a b w s y} : AddExpectedFailureAt a b w s y ↔ y = addExpectedFailure a b w s := attrElse_iff (fun _ => by ut) fun _ _ => by ut
theorem addUnexpectedSuccess_iff {a w s y} : AddUnexpectedSuccessAt a w s y ↔ y = addUnexpectedSuccess a w s := attrElse_iff (fun _ => by unfold unexpectedX; ut) fun _ _ => by ut
theorem addDuration_iff {a b w s y} : AddDurationAt a b w s y ↔ y = addDuration a b w s := attrElse_iff (fun _ => by ut) fun _ _ => by ut
def callSetUp : M V := do let _ ← call "self.setUp"; return .none
def callTearDown : M V := do let _ ← call "self.tearDown"; return .none
def callCleanup (f : V) (args : List V) (kw : Names) : M V := do let _ ← callV f args kw; return .none
def callTestMethod (method : V) : M V := do
  let r ← callV method
  if r = .none then return .none else do
    let m ← shown method
    let k ← readA (← call "type" [r]) "__name__"
    let k ← reprM k
    let more ← truthM (← call "inspect.iscoroutine" [r])
    let _ ← call "warnings.warn" [.str (cs "It is deprecated to return a value that is not None from a test case (" ++ (m ++ (cs " returned " ++ (k ++ (cs ")" ++ if more = true then cs ". Maybe you forgot to use IsolatedAsyncioTestCase as the base class?" else []))))),
      cls "DeprecationWarning"] [(cs "stacklevel", .int 3)]
    return .none
def CallTestMethodAt (method : V) (w : World) (s : S) (y : R V) : Prop := Called method [] [] w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none →
  Shown method w s y fun m s => On (w.ask "type" [r] s) y fun k s => Read k "__name__" w s y fun k s => Repr k w s y fun k s => On (w.ask "inspect.iscoroutine" [r] s) y fun b s => Truth b w s y fun b s =>
    ∀ more, (b = true → more = cs ". Maybe you forgot to use IsolatedAsyncioTestCase as the base class?") → (¬b = true → more = []) →
      On (w.ask "warnings.warn" [.str (cs "It is deprecated to return a value that is not None from a test case (" ++ (m ++ (cs " returned " ++ (k ++ (cs ")" ++ more))))), .meth (cs "DeprecationWarning")] s [(cs "stacklevel", .int 3)]) y fun _ s => y = (.ok .none, s))
theorem callTestMethod_iff {a w s y} : CallTestMethodAt a w s y ↔ y = callTestMethod a w s := by
  unfold callTestMethod CallTestMethodAt; simp only [bind_run, ite_run, ask_run, then_then, then_ite, pure_run, then_ok]
  refine called_iff fun _ _ => if_iff Iff.rfl (shown_iff fun _ _ => on_iff fun _ _ => read_iff fun _ _ => repr_iff fun _ _ => on_iff fun _ _ => truth_iff fun b s => ?_)
  cases b
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l [] (fun q => by cases q) fun _ => rfl), fun l m _ h => by rw [h (by decide)]; exact (on_iff fun _ _ => Iff.rfl).2 l⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l _ (fun _ => rfl) fun q => absurd rfl q), fun l m h _ => by rw [h rfl]; exact (on_iff fun _ _ => Iff.rfl).2 l⟩
def callRun (args : List V) (kw : Names) : M V := call "self.run" args kw
def skipTest (reason : V) : M V := do raiseV (← call "SkipTest" [reason])
def failU (c : T) (msg : V) : M V := do let f ← sf c "failureException"; raiseV (← callV f [msg])
def failUA (c : T) (msg : Option V) : M V := failU c (dflt msg .none)
def FailAt (c : T) (msg : V) (w : World) (s : S) (y : R V) : Prop := Self s c "failureException" y fun f => Called f [msg] [] w s y fun e s => Raised e s y
theorem failU_iff {c m w s y} : FailAt c m w s y ↔ y = failU c m w s := by unfold failU FailAt; utc

/-! ### FunctionTestCase (:1570-1616) -/
def ftInit (f setUp tearDown description : V) : M V := do
  let _ ← call "super().__init__"
  puts [(cs "self._setUpFunc", setUp), (cs "self._tearDownFunc", tearDown), (cs "self._testFunc", f), (cs "self._description", description)]
  return .none
def ftInitA (f : V) (setUp tearDown description : Option V) : M V := ftInit f (dflt setUp .none) (dflt tearDown .none) (dflt description .none)
/-- `if self.n is not None: self.n()` -/
def ftHook (n : String) (c : T) : M V := do if (← sf c n) = .none then return .none else do let _ ← callV (← sf c n); return .none
def ftRun (c : T) : M V := do let _ ← callV (← sf c "_testFunc"); return .none
def ftId (c : T) : M V := do readP (← sf c "_testFunc") "__name__"
def ftFields : List String := ["_setUpFunc", "_tearDownFunc", "_testFunc", "_description"]
def ftEq (c d : T) (other : V) : M V := do if (← call "isinstance" [other, .meth c]).tru = false then return notImpl else sameFields c d ftFields
def ftHash (c : T) : M V := do call "hash" [V.list (.meth c :: (← fieldsOf c ftFields))]
def ftStr (c : T) : M V := do
  let k ← strM (← className c)
  let n ← strM (← readP (← sf c "_testFunc") "__name__")
  return .str (k ++ (cs " (" ++ (n ++ cs ")")))
def ftRepr (c : T) : M V := do
  let k ← strM (← className c)
  let f ← strM (← sf c "_testFunc")
  return .str (cs "<" ++ (k ++ (cs " tec=" ++ (f ++ cs ">"))))
def ftShort (c : T) : M V := do
  let d ← sf c "_description"
  if d ≠ .none then return d else do
    match ← readP (← sf c "_testFunc") "__doc__" with
    | .str t => return (if strip (t.takeWhile (· ≠ 10)) = [] then .none else .str (strip (t.takeWhile (· ≠ 10))))
    | v => if v.tru = false then return .none else if plain v = true then raise (noAttrOf v "split") else raise badShape
def FtInitAt (f setUp tearDown description : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [] s) y fun _ s => y = (.ok .none, s.put [(cs "self._setUpFunc", setUp), (cs "self._tearDownFunc", tearDown), (cs "self._testFunc", f), (cs "self._description", description)])
theorem ftInit_iff {a b c d w s y} : FtInitAt a b c d w s y ↔ y = ftInit a b c d w s := by unfold ftInit FtInitAt; ut
def FtHookAt (n : String) (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c n y fun f => (f = .none → y = (.ok .none, s)) ∧ (¬f = .none → Called f [] [] w s y fun _ s => y = (.ok .none, s))
theorem ftHook_iff {n c w s y} : FtHookAt n c w s y ↔ y = ftHook n c w s := by
  unfold ftHook FtHookAt Self Field; simp only [bind_run, ite_run]
  cases q : s.attrs (cs ("self" ++ "." ++ n)) with
  | none => have e : sf c n w s = (.error (noField c n), s) := by unfold sf fieldM; rw [q]
            rw [e]; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ p => by cases p⟩⟩
  | some f => have e : sf c n w s = (.ok f, s) := by unfold sf fieldM; rw [q]
              simp only [e, then_ok]
              have := if_iff (c := f = .none) (y := y) (a := (.ok .none, s)) Iff.rfl (called_iff (f := f) (a := []) (kw := []) (w := w) (s := s) (K := fun _ s => y = (.ok .none, s)) (k := fun _ s => (.ok .none, s)) fun _ _ => Iff.rfl)
              exact ⟨fun l => this.1 (l.2 f rfl), fun l => ⟨fun p => (by cases p), fun _ p => by cases p; exact this.2 l⟩⟩
def FtRunAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_testFunc" y fun f => Called f [] [] w s y fun _ s => y = (.ok .none, s)
theorem ftRun_iff {c w s y} : FtRunAt c w s y ↔ y = ftRun c w s := by unfold ftRun FtRunAt; utc
def FtIdAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_testFunc" y fun f => ReadP f "__name__" w s y fun n s => y = (.ok n, s)
theorem ftId_iff {c w s y} : FtIdAt c w s y ↔ y = ftId c w s := by unfold ftId FtIdAt; simp only [bind_run]; exact self_iff fun _ => readP_run
def FtEqAt (c d : T) (other : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [other, .meth c] s) y fun b s => (b.tru = false → y = (.ok (.meth (cs "NotImplemented")), s)) ∧ (¬b.tru = false → SameFields c d w y ["_setUpFunc", "_tearDownFunc", "_testFunc", "_description"] s)
theorem ftEq_iff {c d o w s y} : FtEqAt c d o w s y ↔ y = ftEq c d o w s := by unfold ftEq FtEqAt; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff Iff.rfl (sameFields_iff _ _)
def FtHashAt (c : T) (w : World) (s : S) (y : R V) : Prop := Field s "self" c "_setUpFunc" y fun a => Field s "self" c "_tearDownFunc" y fun b => Field s "self" c "_testFunc" y fun f => Field s "self" c "_description" y fun d => y = w.ask "hash" [V.list [.meth c, a, b, f, d]] s
theorem ftHash_iff {c w s y} : FtHashAt c w s y ↔ y = ftHash c w s := by
  unfold ftHash ftFields fieldsOf fieldsOf fieldsOf fieldsOf fieldsOf; simp only [bind_run, then_then, pure_run, then_ok]
  exact field_iff fun _ => field_iff fun _ => field_iff fun _ => field_iff fun _ => Iff.rfl
def FtStrAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "strclass" [.meth c] s) y fun k s => Str k w s y fun k s => Self s c "_testFunc" y fun f => ReadP f "__name__" w s y fun n s => Str n w s y fun n s => y = (.ok (.str (k ++ (cs " (" ++ (n ++ cs ")")))), s)
def FtReprAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "strclass" [.meth c] s) y fun k s => Str k w s y fun k s => Self s c "_testFunc" y fun f => Str f w s y fun f s => y = (.ok (.str (cs "<" ++ (k ++ (cs " tec=" ++ (f ++ cs ">"))))), s)
theorem ftStr_iff {c w s y} : FtStrAt c w s y ↔ y = ftStr c w s := by unfold ftStr FtStrAt className; utc
theorem ftRepr_iff {c w s y} : FtReprAt c w s y ↔ y = ftRepr c w s := by unfold ftRepr FtReprAt className; utc
/-- The first line, before anything is taken off its ends; None when it is blank -/
def FtShortAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_description" y fun d => (d ≠ .none → y = (.ok d, s)) ∧ (¬d ≠ .none → Self s c "_testFunc" y fun f => ReadP f "__doc__" w s y fun d s =>
  (∀ t, d = .str t → ∃ l r, FirstOf t l ∧ Trim l r ∧ (r = [] → y = (.ok .none, s)) ∧ (¬r = [] → y = (.ok (.str r), s))) ∧
  ((∀ t, d ≠ .str t) → (d.tru = false → y = (.ok .none, s)) ∧ (¬d.tru = false → (plain d = true → y = (.error (noAttrOf d "split"), s)) ∧ (¬plain d = true → y = (.error badShape, s)))))
theorem ftShort_iff {c w s y} : FtShortAt c w s y ↔ y = ftShort c w s := by
  unfold ftShort FtShortAt; simp only [bind_run, ite_run, then_then]
  refine self_iff fun d => if_iff Iff.rfl (self_iff fun f => readP_iff fun d s => ?_)
  have other : ∀ d : V, (∀ t, d ≠ .str t) → (((∀ t, d = .str t → ∃ l r, FirstOf t l ∧ Trim l r ∧ (r = [] → y = (.ok .none, s)) ∧ (¬r = [] → y = (.ok (.str r), s))) ∧
      ((∀ t, d ≠ .str t) → (d.tru = false → y = (.ok .none, s)) ∧ (¬d.tru = false → (plain d = true → y = (.error (noAttrOf d "split"), s)) ∧ (¬plain d = true → y = (.error badShape, s))))) ↔
      y = (if d.tru = false then return .none else if plain d = true then raise (noAttrOf d "split") else raise badShape : M V) w s) := fun d h => by
    simp only [ite_run]; exact ⟨fun l => (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)).1 (l.2 h), fun l => ⟨fun _ q => absurd q (h _), fun _ => (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)).2 l⟩⟩
  cases d with
  | str t =>
    simp only [firstOf_iff, trim_iff]
    show _ ↔ y = (.ok (if strip (t.takeWhile (· ≠ 10)) = [] then .none else .str (strip (t.takeWhile (· ≠ 10)))), s)
    have e : ((.ok (if strip (t.takeWhile (· ≠ 10)) = [] then .none else .str (strip (t.takeWhile (· ≠ 10)))), s) : R V) = if strip (t.takeWhile (· ≠ 10)) = [] then (.ok .none, s) else (.ok (.str (strip (t.takeWhile (· ≠ 10)))), s) := by split <;> rfl
    rw [e]; exact ⟨fun l => (by obtain ⟨_, _, rfl, rfl, h⟩ := l.1 t rfl; exact (if_iff Iff.rfl Iff.rfl).1 h), fun l => ⟨fun _ q => (by cases q; exact ⟨_, _, rfl, rfl, (if_iff Iff.rfl Iff.rfl).2 l⟩), fun q => absurd rfl (q t)⟩⟩
  | _ => exact other _ fun _ q => by cases q

/-! ### _SubTest (:1621-1652) -/
def subInit (testCase message params : V) : M V := do
  let _ ← call "super().__init__"
  puts [(cs "self._message", message), (cs "self.test_case", testCase), (cs "self.params", params)]
  set "self.failureException" (← readP testCase "failureException")
  return .none
def subRun : M V := raise (builtinX "NotImplementedError" ["RuntimeError"] (cs "subtests cannot be run directly"))
def sentinel : V := .meth (cs "sentinel")
def descItems : Names → M (List T)
  | [] => return []
  | (k, v) :: l => do let v ← reprM v; return (k ++ (cs "=" ++ v)) :: (← descItems l)
def joinT (sep : T) : List T → T | [] => [] | [a] => a | a :: l => a ++ (sep ++ joinT sep l)
def subDescription (c : T) : M V := do
  let m ← sf c "_message"
  let a ← (if m = sentinel then return [] else do return [cs "[" ++ ((← shown m) ++ cs "]")] : M (List T))
  let p ← sf c "params"
  let b ← (if p.tru = false then return [] else match namesOf p with | some l => do return [cs "(" ++ (joinT (cs ", ") (← noStopM (descItems l)) ++ cs ")")] | none => raise badShape : M (List T))
  return .str (if a ++ b = [] then cs "(<subtest>)" else joinT (cs " ") (a ++ b))
def subId (c : T) : M V := do
  let i ← callV (← readP (← sf c "test_case") "id")
  let d ← call "self._subDescription"
  let i ← shown i; let d ← shown d
  return .str (i ++ (cs " " ++ d))
def subShort (c : T) : M V := do callV (← readP (← sf c "test_case") "shortDescription")
def subStr (c : T) : M V := do
  let t ← sf c "test_case"
  let d ← call "self._subDescription"
  let t ← shown t; let d ← shown d
  return .str (t ++ (cs " " ++ d))
def SubInitAt (testCase message params : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [] s) y fun _ s => ReadP testCase "failureException" w (s.put [(cs "self._message", message), (cs "self.test_case", testCase), (cs "self.params", params)]) y fun f s => y = (.ok .none, s.put [(cs "self.failureException", f)])
theorem subInit_iff {a b c w s y} : SubInitAt a b c w s y ↔ y = subInit a b c w s := by unfold subInit SubInitAt; ut
/-- The texts `k=v`, with repr of the value; ts are those before. -/
def Items {β : Type} (w : World) (y : R β) (K : List T → S → Prop) : Names → List T → S → Prop
  | [], ts, s => K ts s
  | (k, v) :: l, ts, s => Repr v w s y fun v s => Items w y K l (ts ++ [k ++ (cs "=" ++ v)]) s
theorem items_iff {β : Type} {w} {y : R β} {K} {k : List T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : ∀ l ts s, Items w y K l ts s ↔ y = Then (descItems l w s) fun t s => k (ts ++ t) s
  | [], ts, s => (h ts s).trans (by unfold descItems; rw [pure_run, then_ok, List.append_nil])
  | (a, v) :: l, ts, s => by
    unfold descItems; simp only [bind_run, then_then, pure_run, then_ok]
    refine repr_iff fun v s => (items_iff h l _ s).trans ?_
    simp only [List.append_assoc, List.singleton_append]
/-- r is the texts of l with sep between two of them. -/
inductive Between (sep : T) : List T → T → Prop
  | none : Between sep [] []
  | one {a} : Between sep [a] a
  | more {a b l r} : Between sep (b :: l) r → Between sep (a :: b :: l) (a ++ (sep ++ r))
theorem between_iff {sep : T} : ∀ {l r}, Between sep l r ↔ r = joinT sep l
  | [], _ => ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .none)⟩
  | [_], _ => ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .one)⟩
  | a :: b :: l, _ => ⟨fun h => (by cases h with | more h => rw [between_iff.1 h]; rfl), fun h => (by subst h; exact .more (between_iff.2 rfl))⟩
/-- The whole text: a is the message in brackets, or nothing, and r the items. -/
def withItems (a : List T) (r : T) : T := match a with | [] => cs "(" ++ (r ++ cs ")") | m :: _ => m ++ (cs " " ++ (cs "(" ++ (r ++ cs ")")))
def ParamsAt (c : T) (a : List T) (w : World) (s : S) (y : R V) : Prop := Self s c "params" y fun p => (p.tru = false → (a = [] → y = (.ok (.str (cs "(<subtest>)")), s)) ∧ ∀ m, a = [m] → y = (.ok (.str m), s)) ∧
  (¬p.tru = false → (∀ l, namesOf p = some l → ∀ x, Items w x (fun ts s => x = (.ok ts, s)) l [] s → ∀ z, NoStop x z → On z y fun ts s => ∀ r, Between (cs ", ") ts r → y = (.ok (.str (withItems a r)), s)) ∧ (namesOf p = none → y = (.error badShape, s)))
def paramsM (c : T) (a : List T) : M V := do
  let p ← sf c "params"
  let b ← (if p.tru = false then return [] else match namesOf p with | some l => do return [cs "(" ++ (joinT (cs ", ") (← noStopM (descItems l)) ++ cs ")")] | none => raise badShape : M (List T))
  return .str (if a ++ b = [] then cs "(<subtest>)" else joinT (cs " ") (a ++ b))
theorem params_iff {c a w s y} (ha : a = [] ∨ ∃ m, a = [m]) : ParamsAt c a w s y ↔ y = paramsM c a w s := by
  unfold ParamsAt paramsM; simp only [bind_run, ite_run, then_ite, pure_run, then_ok]
  refine self_iff fun p => if_iff ?_ ?_
  · rcases ha with rfl | ⟨m, rfl⟩
    · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2 m rfl, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l⟩⟩
  · cases namesOf p with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some l =>
      simp only [bind_run, then_then, pure_run, then_ok]
      have it : ∀ x, Items w x (fun ts s => x = (.ok ts, s)) l [] s ↔ x = descItems l w s := fun x => by
        have := items_iff (w := w) (y := x) (K := fun ts s => x = (.ok ts, s)) (k := fun t s => (.ok t, s)) (fun _ _ => Iff.rfl) l [] s
        simp only [List.nil_append] at this; rwa [then_pure] at this
      have := (one_iff (Q := fun x => ∀ z, NoStop x z → On z y fun ts s => ∀ r, Between (cs ", ") ts r → y = (.ok (.str (withItems a r)), s)) it).trans ((one_iff fun _ => noStop_iff).trans (on_iff
        (k := fun t s => (.ok (.str (if a ++ [cs "(" ++ (joinT (cs ", ") t ++ cs ")")] = [] then cs "(<subtest>)" else joinT (cs " ") (a ++ [cs "(" ++ (joinT (cs ", ") t ++ cs ")")]))), s)) fun t s => by
          refine (one_iff fun _ => between_iff).trans ?_
          rcases ha with rfl | ⟨m, rfl⟩ <;> exact Iff.rfl))
      exact ⟨fun q => this.1 (q.1 l rfl), fun q => ⟨fun _ p => (by cases p; exact this.2 q), fun p => by cases p⟩⟩
def SubDescriptionAt (c : T) (w : World) (s : S) (y : R V) : Prop :=
  Self s c "_message" y fun m => (m = .meth (cs "sentinel") → ParamsAt c [] w s y) ∧ (¬m = .meth (cs "sentinel") → Shown m w s y fun m s => ParamsAt c [cs "[" ++ (m ++ cs "]")] w s y)
theorem subDescription_iff {c w s y} : SubDescriptionAt c w s y ↔ y = subDescription c w s := by
  have e : subDescription c = (do let m ← sf c "_message"; let a ← (if m = sentinel then return [] else do return [cs "[" ++ ((← shown m) ++ cs "]")] : M (List T)); paramsM c a) := rfl
  rw [e]; unfold SubDescriptionAt sentinel; simp only [bind_run, ite_run, pure_run, then_then, then_ite, then_ok]
  exact self_iff fun m => if_iff (params_iff (.inl rfl)) (shown_iff fun m s => params_iff (.inr ⟨_, rfl⟩))
def SubIdAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "test_case" y fun t => ReadP t "id" w s y fun f s => Called f [] [] w s y fun i s => On (w.ask "self._subDescription" [] s) y fun d s => Shown i w s y fun i s => Shown d w s y fun d s => y = (.ok (.str (i ++ (cs " " ++ d))), s)
def SubShortAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "test_case" y fun t => ReadP t "shortDescription" w s y fun f s => Called f [] [] w s y fun r s => y = (.ok r, s)
def SubStrAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "test_case" y fun t => On (w.ask "self._subDescription" [] s) y fun d s => Shown t w s y fun t s => Shown d w s y fun d s => y = (.ok (.str (t ++ (cs " " ++ d))), s)
theorem subId_iff {c w s y} : SubIdAt c w s y ↔ y = subId c w s := by unfold subId SubIdAt; utc
theorem called_run {f a k w s} {y : R V} : (Called f a k w s y fun r s => y = (.ok r, s)) ↔ y = callV f a k w s := by
  have := called_iff (f := f) (a := a) (kw := k) (w := w) (s := s) (y := y) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
theorem subShort_iff {c w s y} : SubShortAt c w s y ↔ y = subShort c w s := by unfold subShort SubShortAt; simp only [bind_run, then_then]; exact self_iff fun _ => readP_iff fun _ _ => called_run
theorem subStr_iff {c w s y} : SubStrAt c w s y ↔ y = subStr c w s := by unfold subStr SubStrAt; utc
end PyLean.TextLibs.Pdb.Out.Dt.Ut
