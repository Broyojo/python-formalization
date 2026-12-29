import PyLean.TextLibs.Pyd.Text

/-! Lib/pydoc.py: what is shown, and in which order (:191-195, 218-309), with the laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### isdata, _is_bound_method (:191-195, 218-228) -/
/-- `a(o) or b(o) or ...`, as a truth value -/
def anyOf (o : V) : List String → M Bool
  | [] => return false
  | n :: l => do if (← call n [o]).truth = true then return true else anyOf o l
def isData (o : V) : M V := do return .bool (!(← anyOf o ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isframe", "inspect.istraceback", "inspect.iscode"]))
/-- The questions one after the other; the first that is true ends them with Y, and N comes behind all. -/
def Asked (o : V) (w : World) (y : R V) (Y N : S → Prop) : List String → S → Prop
  | [], s => N s
  | n :: l, s => On (w.ask n [o] s) y fun v s => (v.truth = true → Y s) ∧ (¬v.truth = true → Asked o w y Y N l s)
theorem asked_iff {o w y} {Y N : S → Prop} {k : Bool → S → R V} (h1 : ∀ s, Y s ↔ y = k true s) (h2 : ∀ s, N s ↔ y = k false s) : ∀ l s, Asked o w y Y N l s ↔ y = Then (anyOf o l w s) k
  | [], s => h2 s
  | n :: l, s => by
    unfold Asked anyOf; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
    exact on_iff fun _ _ => if_iff (h1 _) (asked_iff h1 h2 l _)
def IsDataAt (o : V) (w : World) (s : S) (y : R V) : Prop := Asked o w y (fun s => y = (.ok (.bool false), s)) (fun s => y = (.ok (.bool true), s)) ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isframe", "inspect.istraceback", "inspect.iscode"] s
theorem isData_iff {o w s y} : IsDataAt o w s y ↔ y = isData o w s := by unfold isData; rw [bind_run]; exact asked_iff (k := fun b s => (.ok (.bool (!b)), s)) (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ _
def isBound (f : V) : M V := do
  if (← call "inspect.ismethod" [f]).truth = true then return .bool true
  else if (← call "inspect.isbuiltin" [f]).truth = true then
    let o ← call "getattr" [f, st "__self__", .none]
    if (← call "inspect.ismodule" [o]).truth = true then return .bool false else return .bool (decide (o ≠ .none))
  else return .bool false
/-- A method is bound; of a function in C the `__self__` says it: it is there, not None, and no module. -/
def IsBoundAt (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.ismethod" [f] s) y fun a s => (a.truth = true → y = (.ok (.bool true), s)) ∧ (¬a.truth = true → On (w.ask "inspect.isbuiltin" [f] s) y fun b s =>
  (b.truth = true → On (w.ask "getattr" [f, .str (cs "__self__"), .none] s) y fun o s => On (w.ask "inspect.ismodule" [o] s) y fun m s =>
    (¬m.truth = true ∧ o ≠ .none → y = (.ok (.bool true), s)) ∧ (m.truth = true ∨ o = .none → y = (.ok (.bool false), s))) ∧ (¬b.truth = true → y = (.ok (.bool false), s)))
theorem isBound_iff {f w s y} : IsBoundAt f w s y ↔ y = isBound f w s := by
  unfold isBound; simp only [bind_run, ite_run, ask_run]
  refine on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff (on_iff fun o _ => on_iff fun m _ => ?_) Iff.rfl)
  by_cases h : m.truth = true <;> by_cases q : o = .none <;> simp [h, q] <;> exact Iff.rfl

/-! ### allmethods, _split_list (:231-256) -/
/-- The values of f for the members of l -/
def gather (f : V → M V) : List V → List V → M (List V)
  | [], a => return a
  | x :: l, a => do gather f l (a ++ [← f x])
def Gather (P : V → S → R V → Prop) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], a, s => K a s
  | x :: l, a, s => Step (P x s) y fun v s => Gather P y K l (a ++ [v]) s
theorem gather_iff {P : V → S → R V → Prop} {f : V → M V} {w} {y : R V} {K} {k : List V → S → R V} (h : ∀ x s z, P x s z ↔ z = f x w s) (hk : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, Gather P y K l a s ↔ y = Then (gather f l a w s) k
  | [], a, s => hk a s
  | x :: l, a, s => by
    unfold Gather gather; simp only [bind_run, then_then]
    exact step_iff (h x s) fun _ _ => gather_iff h hk l _ _
/-- The first members of the pairs -/
def firsts : List V → Option (List V)
  | [] => some []
  | p :: l => match p.members with | some [a, _] => (firsts l).map (a :: ·) | _ => none
def keysOf : V → Option (List V) | .dict l => l.members.bind firsts | _ => none
def namesM (o : Option (List V)) : M (List V) := match o with | some l => return l | none => raise badShape
def baseNames : List V → List V → M (List V)
  | [], a => return a
  | b :: l, a => do let d ← call "allmethods" [b]; let k ← namesM (keysOf d); baseNames l (a ++ k)
def pairsV : List V → List V → List V | a :: l, b :: r => V.list [a, b] :: pairsV l r | _, _ => []
def allMethods (cl : V) : M V := do
  let own ← namesM (firsts (← listM (← call "inspect.getmembers" [cl, .meth (cs "isroutine")])))
  let bases ← listM (← readP cl "__bases__")
  let names := (← baseNames bases own).eraseDups
  let vs ← gather (fun n => call "getattr" [cl, n]) names []
  return .dict (V.list (pairsV names vs))
def Known (o : Option (List V)) (s : S) (y : R V) (K : List V → Prop) : Prop := (∀ l, o = some l → K l) ∧ (o = none → y = (.error badShape, s))
theorem known_iff {o : Option (List V)} {s : S} {y : R V} {w K} {k : List V → S → R V} (h : ∀ l, K l ↔ y = k l s) : Known o s y K ↔ y = Then (namesM o w s) k := by
  cases o with
  | none => simp only [Known, reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact Iff.rfl
  | some l => simp only [Known, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; exact h l
def BaseNames (w : World) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], a, s => K a s
  | b :: l, a, s => On (w.ask "allmethods" [b] s) y fun d s => Known (keysOf d) s y fun k => BaseNames w y K l (a ++ k) s
theorem baseNames_iff {w y K} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, BaseNames w y K l a s ↔ y = Then (baseNames l a w s) k
  | [], a, s => h a s
  | b :: l, a, s => by unfold BaseNames baseNames; simp only [bind_run, ask_run, then_then]; exact on_iff fun _ _ => known_iff fun _ => baseNames_iff h l _ _
/-- The names of its own routines, and then those of allmethods of each base, each name once and at its first place; the value of a name is what cl has for it. -/
def AllMethodsAt (cl : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.getmembers" [cl, .meth (cs "isroutine")] s) y fun m s => IsList m s y fun m => Known (firsts m) s y fun own =>
  ReadP cl "__bases__" w s y fun b s => IsList b s y fun bases => BaseNames w y (fun all s => Gather (fun n s z => z = w.ask "getattr" [cl, n] s) y (fun vs s => y = (.ok (.dict (V.list (pairsV all.eraseDups vs))), s)) all.eraseDups [] s) bases own s
theorem allMethods_iff {cl w s y} : AllMethodsAt cl w s y ↔ y = allMethods cl w s := by
  unfold allMethods; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isList_iff fun _ => known_iff fun _ => readP_iff fun _ _ => isList_iff fun _ =>
    baseNames_iff (k := fun a s => Then (gather (fun n => call "getattr" [cl, n]) a.eraseDups [] w s) fun v s => (.ok (.dict (V.list (pairsV a.eraseDups v))), s))
      (fun a _ => gather_iff (f := fun n => call "getattr" [cl, n]) (k := fun v s => (.ok (.dict (V.list (pairsV a.eraseDups v))), s)) (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ _) _ _ _
def splitBy_ (p : V) : List V → List V → List V → M V
  | [], a, b => return V.list [V.list a, V.list b]
  | x :: l, a, b => do if (← call "call" [p, x]).truth = true then splitBy_ p l (a ++ [x]) b else splitBy_ p l a (b ++ [x])
def splitList (l p : V) : M V := do splitBy_ p (← listM l) [] []
def SplitBy (p : V) (w : World) (y : R V) : List V → List V → List V → S → Prop
  | [], a, b, s => y = (.ok (V.list [V.list a, V.list b]), s)
  | x :: l, a, b, s => On (w.ask "call" [p, x] s) y fun v s => (v.truth = true → SplitBy p w y l (a ++ [x]) b s) ∧ (¬v.truth = true → SplitBy p w y l a (b ++ [x]) s)
def SplitListAt (l p : V) (w : World) (s : S) (y : R V) : Prop := IsList l s y fun l => SplitBy p w y l [] [] s
theorem splitBy_iff {p w y} : ∀ l a b s, SplitBy p w y l a b s ↔ y = splitBy_ p l a b w s
  | [], _, _, _ => Iff.rfl
  | x :: l, a, b, s => by unfold SplitBy splitBy_; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff (splitBy_iff l _ _ _) (splitBy_iff l _ _ _)
theorem splitList_iff {l p w s y} : SplitListAt l p w s y ↔ y = splitList l p w s := by unfold splitList; rw [bind_run]; exact isList_iff fun _ => splitBy_iff _ _ _ _

/-! ### visiblename (:260-284) -/
def redundant : List T := ["__author__", "__builtins__", "__credits__", "__date__", "__doc__", "__file__", "__spec__", "__loader__", "__module__", "__name__", "__package__", "__path__", "__qualname__", "__slots__", "__version__", "__static_attributes__", "__firstlineno__", "__annotate_func__", "__annotations_cache__"].map cs
/-- `_future_feature_names`: `__future__.all_feature_names` (Lib/__future__.py:52-63) -/
def futureNames : List T := ["nested_scopes", "generators", "division", "absolute_import", "with_statement", "print_function", "unicode_literals", "barry_as_FLUFL", "generator_stop", "annotations"].map cs
def starts (p t : T) : Prop := p <+: t
instance (p t : T) : Decidable (starts p t) := inferInstanceAs (Decidable (p <+: t))
/-- `name in all` -/
def inM (name : T) (all : V) : M V := match all with
  | .str t => return .bool (decide (name <:+: t))
  | all => if plain all = true then raise (noIn all) else match all.members with
    | some l => if l.all plain = true then return .bool (decide (V.str name ∈ l)) else raise badShape
    | none => call "in" [.str name, all]
def visibleEnd (name : T) (all : V) : M V := if all = .none then return .bool (decide ¬starts [95] name) else inM name all
def visibleName (name all obj : V) : M V := do
  if (∃ t ∈ redundant, name = .str t) then return .int 0
  else
    let t ← asText name "startswith"
    if starts [95, 95] t ∧ [95, 95] <:+ t then return .int 1
    else
      let fields ← (if starts [95] t then call "hasattr" [obj, st "_fields"] else return .none)
      if fields.truth = true then return .bool true
      else if obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames then
        if (← call "isinstance" [← call "getattr" [obj, .str t, .none], .meth (cs "_Feature")]).truth = true then return .bool false else visibleEnd t all
      else visibleEnd t all
def visibleNameA (name : V) (all obj : Option V) : M V := visibleName name (dflt all .none) (dflt obj .none)
/-- A text has name in it, a list has it as a member; another object is asked. -/
def InAt (name : T) (all : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ t, all = .str t → ((∃ a b, t = a ++ (name ++ b)) → y = (.ok (.bool true), s)) ∧ ((¬∃ a b, t = a ++ (name ++ b)) → y = (.ok (.bool false), s))) ∧
  ((∀ t, all ≠ .str t) → (plain all = true → y = (.error (typeX (cs "argument of type '" ++ (typeName all ++ cs "' is not a container or iterable"))), s)) ∧ (¬plain all = true →
    (∀ l, all.members = some l → ((∀ x ∈ l, plain x = true) → (V.str name ∈ l → y = (.ok (.bool true), s)) ∧ (¬V.str name ∈ l → y = (.ok (.bool false), s))) ∧ ((¬∀ x ∈ l, plain x = true) → y = (.error badShape, s))) ∧
    (all.members = none → y = w.ask "in" [.str name, all] s)))
theorem in_iff {n all w s y} : InAt n all w s y ↔ y = inM n all w s := by
  have two : ∀ (c : Prop) [Decidable c], ((c → y = (.ok (.bool true), s)) ∧ (¬c → y = (.ok (.bool false), s))) ↔ y = (.ok (.bool (decide c)), s) := fun c _ => by by_cases h : c <;> simp [h]
  by_cases q : ∃ t, all = .str t
  · obtain ⟨t, rfl⟩ := q
    have e : (∃ a b, t = a ++ (n ++ b)) ↔ n <:+: t := ⟨fun ⟨a, b, h⟩ => ⟨a, b, by rw [h]; simp⟩, fun ⟨a, b, h⟩ => ⟨a, b, by rw [← h]; simp⟩⟩
    constructor
    · intro l; have := l.1 t rfl; rw [e] at this; exact (two _).1 this
    · intro l; exact ⟨fun t' p => by cases p; rw [e]; exact (two _).2 l, fun h => absurd rfl (h t)⟩
  · have ne : ∀ t, all ≠ .str t := fun t p => q ⟨t, p⟩
    have e : inM n all = if plain all = true then raise (noIn all) else match all.members with
      | some l => if l.all plain = true then return .bool (decide (V.str n ∈ l)) else raise badShape
      | none => call "in" [.str n, all] := by cases all <;> first | exact absurd rfl (ne _) | rfl
    rw [e, ite_run]
    have z : ((plain all = true → y = (.error (noIn all), s)) ∧ (¬plain all = true →
    (∀ l, all.members = some l → ((∀ x ∈ l, plain x = true) → (V.str n ∈ l → y = (.ok (.bool true), s)) ∧ (¬V.str n ∈ l → y = (.ok (.bool false), s))) ∧ ((¬∀ x ∈ l, plain x = true) → y = (.error badShape, s))) ∧
    (all.members = none → y = w.ask "in" [.str n, all] s))) ↔ y = if plain all = true then (raise (noIn all) : M V) w s else (match all.members with
      | some l => if l.all plain = true then return .bool (decide (V.str n ∈ l)) else raise badShape
      | none => call "in" [.str n, all] : M V) w s := by
      refine if_iff Iff.rfl ?_
      cases all.members with
      | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact Iff.rfl
      | some l => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, ← List.all_eq_true, ite_run]; exact if_iff (two _) Iff.rfl
    exact ⟨fun l => z.1 (l.2 ne), fun l => ⟨fun t p => absurd p (ne t), fun _ => z.2 l⟩⟩
/-- What decides at the end: `__all__` when there is one, else the first character -/
def ShownAt (t : T) (all : V) (w : World) (s : S) (y : R V) : Prop := (all = .none → (t.head? = some 95 → y = (.ok (.bool false), s)) ∧ (¬t.head? = some 95 → y = (.ok (.bool true), s))) ∧ (¬all = .none → InAt t all w s y)
theorem starts1 {t : T} : starts [95] t ↔ t.head? = some 95 := by unfold starts; cases t <;> simp [List.cons_prefix_cons, eq_comm]
theorem shown_iff {t all w s y} : ShownAt t all w s y ↔ y = visibleEnd t all w s := by
  unfold visibleEnd; rw [ite_run]; refine if_iff ?_ in_iff
  by_cases h : t.head? = some 95
  · simp only [h, true_implies, not_true_eq_false, false_implies, and_true, starts1, decide_false]; exact Iff.rfl
  · simp only [h, false_implies, not_false_eq_true, true_implies, true_and, starts1, decide_true]; exact Iff.rfl
/-- 0 for a name that is written elsewhere; 1 for another one with two underscores on both sides; True for one with an underscore in a namedtuple; False for a feature of `__future__`; then `__all__` or the underscore decides. -/
def VisibleAt (name all obj : V) (w : World) (s : S) (y : R V) : Prop := ((∃ t ∈ redundant, name = .str t) → y = (.ok (.int 0), s)) ∧ (¬(∃ t ∈ redundant, name = .str t) → AsText name "startswith" s y fun t =>
  (starts [95, 95] t ∧ [95, 95] <:+ t → y = (.ok (.int 1), s)) ∧ (¬(starts [95, 95] t ∧ [95, 95] <:+ t) →
    let Rest (s : S) : Prop := (obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames → On (w.ask "getattr" [obj, .str t, .none] s) y fun f s => On (w.ask "isinstance" [f, .meth (cs "_Feature")] s) y fun b s =>
      (b.truth = true → y = (.ok (.bool false), s)) ∧ (¬b.truth = true → ShownAt t all w s y)) ∧ (¬(obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames) → ShownAt t all w s y)
    (starts [95] t → On (w.ask "hasattr" [obj, .str (cs "_fields")] s) y fun f s => (f.truth = true → y = (.ok (.bool true), s)) ∧ (¬f.truth = true → Rest s)) ∧ (¬starts [95] t → Rest s)))
theorem visible_iff {n all obj w s y} : VisibleAt n all obj w s y ↔ y = visibleName n all obj w s := by
  unfold visibleName; simp only [bind_run, ite_run, ask_run, then_ite, pure_run, then_ok]
  have rest : ∀ t s, ((obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames → On (w.ask "getattr" [obj, .str t, .none] s) y fun f s => On (w.ask "isinstance" [f, .meth (cs "_Feature")] s) y fun b s =>
      (b.truth = true → y = (.ok (.bool false), s)) ∧ (¬b.truth = true → ShownAt t all w s y)) ∧ (¬(obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames) → ShownAt t all w s y)) ↔
      y = if obj ≠ .meth (cs "__future__") ∧ t ∈ futureNames then Then (w.ask "getattr" [obj, .str t, .none] s) fun f s => Then (w.ask "isinstance" [f, .meth (cs "_Feature")] s) fun b s => if b.truth = true then (.ok (.bool false), s) else visibleEnd t all w s
        else visibleEnd t all w s := fun t s => if_iff (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl shown_iff) shown_iff
  refine if_iff Iff.rfl (asText_iff fun t => if_iff Iff.rfl (if_iff (on_iff fun _ _ => if_iff Iff.rfl (rest _ _)) ?_))
  exact (rest _ _).trans (by rw [if_neg (show ¬V.none.truth = true by decide)])

/-! ### classify_class_attrs, sort_attributes (:286-309) -/
def quad (v : V) : M (V × V × V × V) := match v.members with | some [a, b, c, d] => return (a, b, c, d) | _ => raise badShape
def IsQuad (v : V) (s : S) (y : R V) (K : V → V → V → V → Prop) : Prop := (∀ a b c d, v.members = some [a, b, c, d] → K a b c d) ∧ ((¬∃ a b c d, v.members = some [a, b, c, d]) → y = (.error badShape, s))
theorem quad_iff {v} {s : S} {y : R V} {w K} {k : V × V × V × V → S → R V} (h : ∀ a b c d, K a b c d ↔ y = k (a, b, c, d) s) : IsQuad v s y K ↔ y = Then (quad v w s) k := by
  by_cases q : ∃ a b c d, v.members = some [a, b, c, d]
  · obtain ⟨a, b, c, d, e⟩ := q
    have : quad v = return (a, b, c, d) := by unfold quad; rw [e]
    rw [this]
    exact ⟨fun l => (h _ _ _ _).1 (l.1 a b c d e), fun l => ⟨fun _ _ _ _ e2 => by rw [e] at e2; cases e2; exact (h _ _ _ _).2 l, fun n => absurd ⟨a, b, c, d, e⟩ n⟩⟩
  · have : quad v = raise badShape := by
      unfold quad; split
      · rename_i a b c d e; exact absurd ⟨a, b, c, d, e⟩ q
      · rfl
    rw [this]; exact ⟨fun l => l.2 q, fun l => ⟨fun a b c d e => absurd ⟨a, b, c, d, e⟩ q, fun _ => l⟩⟩
def classifyOne (x : V) : M V := do
  let (name, kind, cls, value) ← quad x
  if (← call "inspect.isdatadescriptor" [value]).truth = true then
    if (← call "isinstance" [value, .meth (cs "property")]).truth = true then
      if (← readP value "fset") = .none then return V.list [name, st "readonly property", cls, value] else return V.list [name, st "data descriptor", cls, value]
    else return V.list [name, st "data descriptor", cls, value]
  else if kind = st "method" then
    if (← call "_is_bound_method" [value]).truth = true then return V.list [name, st "static method", cls, value] else return x
  else return x
def classify (o : V) : M V := do return V.list (← gather classifyOne (← listM (← call "inspect.classify_class_attrs" [o])) [])
/-- A data descriptor is called so whatever inspect calls it, or a readonly property when it is a property without fset; a method that is bound is a static method; every other entry stays as it is. -/
def ClassifyOneAt (w : World) (x : V) (s : S) (y : R V) : Prop := IsQuad x s y fun name kind cls value =>
  let Is (k : String) (s : S) : Prop := y = (.ok (V.list [name, .str (cs k), cls, value]), s)
  On (w.ask "inspect.isdatadescriptor" [value] s) y fun d s =>
  (d.truth = true → On (w.ask "isinstance" [value, .meth (cs "property")] s) y fun p s => (p.truth = true → ReadP value "fset" w s y fun f s => (f = .none → Is "readonly property" s) ∧ (¬f = .none → Is "data descriptor" s)) ∧ (¬p.truth = true → Is "data descriptor" s)) ∧
  (¬d.truth = true → (kind = .str (cs "method") → On (w.ask "_is_bound_method" [value] s) y fun b s => (b.truth = true → Is "static method" s) ∧ (¬b.truth = true → y = (.ok x, s))) ∧ (¬kind = .str (cs "method") → y = (.ok x, s)))
theorem classifyOne_iff {w x s y} : ClassifyOneAt w x s y ↔ y = classifyOne x w s := by
  unfold classifyOne; simp only [bind_run, ite_run, ask_run]
  exact quad_iff fun _ _ _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl) (if_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl)
def ClassifyAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.classify_class_attrs" [o] s) y fun l s => IsList l s y fun l => Gather (ClassifyOneAt w) y (fun r s => y = (.ok (V.list r), s)) l [] s
theorem classify_iff {o w s y} : ClassifyAt o w s y ↔ y = classify o w s := by
  unfold classify; simp only [bind_run, ask_run]; exact on_iff fun _ _ => isList_iff fun _ => gather_iff (P := ClassifyOneAt w) (f := classifyOne) (k := fun r s => (.ok (V.list r), s)) (fun _ _ _ => classifyOne_iff) (fun _ _ => Iff.rfl) _ _ _
/-- The members of `_fields` as they are iterated and hashed; none for a TypeError -/
def fieldNames : V → Option (List V)
  | .str t => some (t.map fun c => .str [c])
  | .none | .bool _ | .int _ | .obj _ | .meth _ => none
  | v => v.members.bind fun l => if l.all (fun x => match x with | .cons .. | .nil | .dict _ => false | _ => true) = true then some l else none
/-- `field_order.get(name, 0)`: the last place counts, from the end -/
def rank (fields : List V) (name : T) : Int := match (fields.reverse).idxOf? (.str name) with | some i => -(i + 1 : Int) | none => 0
abbrev Key := Int × T
def lessK (a b : Key) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
instance (a b : Key) : Decidable (lessK a b) := inferInstanceAs (Decidable (_ ∨ _))
def insertK {α : Type} (key : α → Key) (x : α) : List α → List α
  | [] => [x]
  | y :: l => if lessK (key y) (key x) then y :: insertK key x l else x :: y :: l
def sortK {α : Type} (key : α → Key) : List α → List α
  | [] => []
  | x :: l => insertK key x (sortK key l)
/-- The name of an entry with the entry -/
def named_ : List V → Option (List (T × V))
  | [] => some []
  | x :: l => match x.members with | some (.str n :: _) => (named_ l).map ((n, x) :: ·) | _ => none
def sortAttrs (attrs o : V) : M V := do
  let fields ← call "getattr" [o, st "_fields", .nil]
  match named_ (← listM attrs) with
  | none => raise badShape
  | some l => return V.list [.none, V.list ((sortK (fun x => (rank ((fieldNames fields).getD []) x.1, x.1)) l).map (·.2))]
/-- r has the entries of l, ordered by the key; entries with one key keep their order. -/
def SortedBy {α : Type} (key : α → Key) (l r : List α) : Prop := r.Pairwise (fun a b => ¬lessK (key b) (key a)) ∧ ∀ k, r.filter (fun x => decide (key x = k)) = l.filter fun x => decide (key x = k)
theorem lessK_irrefl (a : Key) : ¬lessK a a := fun h => h.elim (fun h => by omega) fun h => List.lt_irrefl _ h.2
theorem lessK_trans {a b c : Key} : lessK a b → lessK b c → lessK a c := by
  rintro (h | ⟨h, h'⟩) (q | ⟨q, q'⟩)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega, List.lt_trans h' q'⟩
theorem lessK_tri {a b : Key} (h : ¬lessK a b) (q : ¬lessK b a) : a = b := by
  have e : a.1 = b.1 := by
    have h1 : ¬a.1 < b.1 := fun x => h (.inl x)
    have h2 : ¬b.1 < a.1 := fun x => q (.inl x)
    omega
  have : a.2 = b.2 := List.le_antisymm (fun x => q (.inr ⟨e.symm, x⟩)) (fun x => h (.inr ⟨e, x⟩))
  exact Prod.ext e this
theorem insertK_filter {α : Type} (key : α → Key) (x : α) (k) : ∀ l, (insertK key x l).filter (fun x => decide (key x = k)) = (x :: l).filter fun x => decide (key x = k)
  | [] => rfl
  | y :: l => by
    unfold insertK; split
    · rename_i h
      rw [List.filter_cons, insertK_filter key x k l]
      by_cases h1 : key x = k <;> by_cases h2 : key y = k <;> simp [List.filter_cons, h1, h2]
      · rw [h1, h2] at h; exact (lessK_irrefl _ h).elim
    · rfl
theorem insertK_mem {α : Type} (key : α → Key) (x : α) : ∀ l z, z ∈ insertK key x l → z = x ∨ z ∈ l
  | [], z, h => by simpa [insertK] using h
  | y :: l, z, h => by
    unfold insertK at h; split at h
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (by simp [h])
      · rcases insertK_mem key x l z h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · exact (List.mem_cons.1 h)
theorem insertK_sorted {α : Type} (key : α → Key) (x : α) : ∀ l, l.Pairwise (fun a b => ¬lessK (key b) (key a)) → (insertK key x l).Pairwise (fun a b => ¬lessK (key b) (key a))
  | [], _ => by simp [insertK]
  | y :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertK; split
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertK_sorted key x l h2⟩
      rcases insertK_mem key x l z hz with rfl | hz
      · exact fun p => lessK_irrefl _ (lessK_trans p q)
      · exact h1 z hz
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact q
      · intro p
        by_cases e : lessK (key x) (key y)
        · exact h1 z hz (lessK_trans p e)
        · rw [lessK_tri e q] at p; exact h1 z hz p
theorem sortK_law {α : Type} (key : α → Key) : ∀ l, SortedBy key l (sortK key l)
  | [] => ⟨List.Pairwise.nil, fun _ => rfl⟩
  | x :: l => ⟨insertK_sorted key x _ (sortK_law key l).1, fun k => by unfold sortK; rw [insertK_filter]; simp only [List.filter_cons, (sortK_law key l).2 k]⟩
theorem sorted_unique {α : Type} (key : α → Key) : ∀ r q : List α, r.Pairwise (fun a b => ¬lessK (key b) (key a)) → q.Pairwise (fun a b => ¬lessK (key b) (key a)) → (∀ k, r.filter (fun x => decide (key x = k)) = q.filter fun x => decide (key x = k)) → r = q
  | [], [], _, _, _ => rfl
  | [], b :: q, _, _, h => by have := h (key b); simp at this
  | a :: r, [], _, _, h => by have := h (key a); simp at this
  | a :: r, b :: q, h1, h2, h => by
    have mem : ∀ {l m : List α} {z}, (∀ k, l.filter (fun x => decide (key x = k)) = m.filter fun x => decide (key x = k)) → z ∈ l → z ∈ m := fun {l m z} h hz => by
      have : z ∈ l.filter fun x => decide (key x = key z) := List.mem_filter.2 ⟨hz, by simp⟩
      rw [h] at this; exact (List.mem_filter.1 this).1
    have low : ∀ {c : α} {l : List α} {z}, (c :: l).Pairwise (fun a b => ¬lessK (key b) (key a)) → z ∈ c :: l → ¬lessK (key z) (key c) := fun {c l z} h hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact lessK_irrefl _
      · exact (List.pairwise_cons.1 h).1 z hz
    have e : key a = key b := lessK_tri (low h2 (mem h List.mem_cons_self)) (low h1 (mem (fun k => (h k).symm) List.mem_cons_self))
    have hd := h (key a)
    simp only [List.filter_cons, e, decide_true, if_true] at hd
    obtain ⟨rfl, -⟩ := List.cons.inj hd
    congr 1
    refine sorted_unique key r q (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2 fun k => ?_
    have := h k
    simp only [List.filter_cons] at this
    split at this
    · exact (List.cons.inj this).2
    · exact this
theorem sortedBy_iff {α : Type} {key : α → Key} {l r : List α} : SortedBy key l r ↔ r = sortK key l :=
  ⟨fun h => sorted_unique key _ _ h.1 (sortK_law key l).1 fun k => (h.2 k).trans ((sortK_law key l).2 k).symm, fun h => h ▸ sortK_law key l⟩
/-- A name of `_fields` comes before all others, in the order of `_fields`, where the last place of a name counts; the others are equal here. -/
def Rank (fields : List V) (name : T) (k : Int) : Prop := (∀ a b, fields = a ++ V.str name :: b → ¬V.str name ∈ b → k = (a.length : Int) - fields.length) ∧ (¬V.str name ∈ fields → k = 0)
theorem rank_iff {f n k} : Rank f n k ↔ k = rank f n := by
  have some_ : ∀ a b, f = a ++ V.str n :: b → ¬V.str n ∈ b → rank f n = (a.length : Int) - f.length := fun a b e h => by
    have : f.reverse.idxOf? (V.str n) = some b.length := by
      rw [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.idxOf?, List.findIdx?_append]
      have : List.findIdx? (fun x => x == V.str n) b.reverse = none := by rw [List.findIdx?_eq_none_iff]; intro x hx; simp; rintro rfl; exact h (List.mem_reverse.1 hx)
      rw [this]; simp [List.findIdx?_cons]
    unfold rank; rw [this, e]; simp; omega
  have none_ : ¬V.str n ∈ f → rank f n = 0 := fun h => by
    have : f.reverse.idxOf? (V.str n) = none := by rw [List.idxOf?, List.findIdx?_eq_none_iff]; intro x hx; simp; rintro rfl; exact h (List.mem_reverse.1 hx)
    unfold rank; rw [this]
  constructor
  · intro ⟨h1, h2⟩
    by_cases q : V.str n ∈ f
    · obtain ⟨u, v, e, hu⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 q)
      have e2 : f = v.reverse ++ V.str n :: u.reverse := by rw [← List.reverse_reverse f, e]; simp
      have hu2 : ¬V.str n ∈ u.reverse := fun h => hu (List.mem_reverse.1 h)
      rw [h1 _ _ e2 hu2, some_ _ _ e2 hu2]
    · rw [h2 q, none_ q]
  · rintro rfl; exact ⟨some_, none_⟩
/-- The answer is None; behind it stands attrs as it is afterwards. A `_fields` that cannot be iterated or hashed counts as an empty one. -/
def SortAttrsAt (attrs o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [o, .str (cs "_fields"), .nil] s) y fun f s => IsList attrs s y fun l =>
  (∀ m, named_ l = some m → ∀ fields, (fieldNames f = some fields ∨ (fieldNames f = none ∧ fields = [])) → ∀ key : T × V → Key, (∀ x, (key x).2 = x.1 ∧ Rank fields x.1 (key x).1) → ∀ r, SortedBy key m r → y = (.ok (V.list [.none, V.list (r.map (·.2))]), s)) ∧
  (named_ l = none → y = (.error badShape, s))
theorem sortAttrs_iff {a o w s y} : SortAttrsAt a o w s y ↔ y = sortAttrs a o w s := by
  unfold sortAttrs; simp only [bind_run, ask_run]
  refine on_iff fun f _ => isList_iff fun l => ?_
  have hf : ∀ (P : List V → Prop), (∀ fields, (fieldNames f = some fields ∨ (fieldNames f = none ∧ fields = [])) → P fields) ↔ P ((fieldNames f).getD []) := fun P => by
    cases fieldNames f <;> simp
  have hk : ∀ (fs : List V) (P : (T × V → Key) → Prop), (∀ key : T × V → Key, (∀ x, (key x).2 = x.1 ∧ Rank fs x.1 (key x).1) → P key) ↔ P fun x => (rank fs x.1, x.1) := fun fs P =>
    ⟨fun h => h _ fun x => ⟨rfl, rank_iff.2 rfl⟩, fun h key q => by
      have : key = fun x => (rank fs x.1, x.1) := funext fun x => Prod.ext (rank_iff.1 (q x).2) (q x).1
      rw [this]; exact h⟩
  cases named_ l with
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact Iff.rfl
  | some m => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, hf, hk, sortedBy_iff, forall_eq]; exact Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
