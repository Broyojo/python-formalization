import PyLean.CoreLibs.Mobj.Attr

/-! The laws of the lookup of an attribute of a module, and their proofs -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-! ### The questions about a spec -/
/-- A spec that is NULL, or without the attribute, is no; else test says it of the attribute. -/
def FlagAt (N : MEnv O E S) (attr : String) (test : O → Op E S Bool) (spec : Option O) (s : S) (y : Res E S Bool) : Prop :=
  Opt spec (y = (.ok false, s)) fun x => Ask (N.optAttr x (N.id attr) s) y fun v s => Opt v (y = (.ok false, s)) fun v => Out (test v s) y id
theorem flag_iff {N : MEnv O E S} {attr test spec s y} : FlagAt N attr test spec s y ↔ Gives (match spec with
  | none => return false
  | some spec => do match ← op (N.optAttr spec (N.id attr)) with
    | none => return false
    | some v => op (test v)) s y := opt_iff gives_pure fun _ => ask_iff fun _ _ => opt_iff gives_pure fun _ => out_one
/-- The origin is there when `has_location` is there and true, and `origin` is there and a str. -/
def OriginAt (N : MEnv O E S) (spec : O) (s : S) (y : Res E S (Option O)) : Prop :=
  Ask (N.optAttr spec (N.id "has_location") s) y fun h s => Opt h (y = (.ok none, s)) fun h => Ask (N.isTrue h s) y fun t s =>
    (¬t = true → y = (.ok none, s)) ∧ (¬¬t = true → Ask (N.optAttr spec (N.id "origin") s) y fun o s => Opt o (y = (.ok none, s)) fun o =>
      (¬(N.chars o).isSome = true → y = (.ok none, s)) ∧ (¬¬(N.chars o).isSome = true → y = (.ok (some o), s)))
theorem origin_iff {N : MEnv O E S} {spec s y} : OriginAt N spec s y ↔ Gives (fileOrigin_ N spec) s y :=
  ask_iff fun _ _ => opt_iff gives_pure fun _ => ask_iff fun _ _ => if_iff gives_pure (ask_iff fun _ _ => opt_iff gives_pure fun _ => if_iff gives_pure gives_pure)

/-! ### A module that may hide another one -/
/-- The directory of the file t, or of the directory of the package when t is its `__init__.py` -/
def Root (t root : List Nat) : Prop := ∃ base, 47 ∉ base ∧ ((base ≠ initPy ∧ t = root ++ 47 :: base) ∨ t = root ++ 47 :: base ++ 47 :: initPy)
/-- The first entry of sys.path at the start, or the working directory for an empty one, is this directory. -/
def Shadows (N : MEnv O E S) (t : List Nat) (s : S) : Prop := ∃ p root, N.sysPath0 = some p ∧ Root t root ∧ ((p ≠ [] ∧ p = root) ∨ (p = [] ∧ N.cwd s = some root))
def ShadowAt (N : MEnv O E S) (origin : Option O) (s : S) (y : Res E S Bool) : Prop :=
  Opt origin (y = (.ok false, s)) fun o => (N.safePath = true → y = (.ok false, s)) ∧ (¬N.safePath = true →
    (0 ∈ (N.chars o).getD [] → y = (.error (.new "ValueError" "embedded null character"), s)) ∧ (0 ∉ (N.chars o).getD [] →
      (Shadows N ((N.chars o).getD []) s → y = (.ok true, s)) ∧ (¬Shadows N ((N.chars o).getD []) s → y = (.ok false, s))))
theorem rsep_none : ∀ {t}, rsep t = none ↔ 47 ∉ t
  | [] => by simp [rsep]
  | c :: l => by
    have ih := @rsep_none l
    unfold rsep; cases h : rsep l with
    | some p => rw [h] at ih; simp at ih; simp [ih]
    | none => rw [h] at ih; simp at ih; by_cases e : c = 47 <;> simp [e, ih, eq_comm]
theorem rsep_some : ∀ {t a b}, rsep t = some (a, b) ↔ t = a ++ 47 :: b ∧ 47 ∉ b
  | [], a, b => by simp [rsep]
  | c :: l, a, b => by
    unfold rsep; cases h : rsep l with
    | some p =>
      obtain ⟨a', b'⟩ := p
      have ih := (@rsep_some l a' b').1 h
      constructor
      · intro e; cases e; exact ⟨by rw [ih.1]; rfl, ih.2⟩
      · rintro ⟨e, hb⟩
        cases a with
        | nil => cases e; exact absurd ih.1 (fun q => hb (by rw [q]; simp))
        | cons x a => cases e; have := h.symm.trans ((@rsep_some (a ++ 47 :: b) a b).2 ⟨rfl, hb⟩); cases this; rfl
    | none =>
      have hl := rsep_none.1 h
      constructor
      · intro e; dsimp only at e; split at e
        · rename_i q; cases e; exact ⟨by rw [q]; rfl, hl⟩
        · cases e
      · rintro ⟨e, hb⟩
        cases a with
        | nil => cases e; exact ite_eq_left rfl
        | cons x a => cases e; exact absurd (by simp) hl
theorem init_no : 47 ∉ initPy := by decide
theorem root_iff {t root} : Root t root ↔ rootOf t = some root := by
  unfold rootOf
  constructor
  · rintro ⟨base, hb, ⟨h, rfl⟩ | rfl⟩
    · rw [(rsep_some (a := root) (b := base)).2 ⟨rfl, hb⟩]; exact ite_eq_right h
    · rw [(rsep_some (a := root ++ 47 :: base) (b := initPy)).2 ⟨rfl, init_no⟩]; dsimp only; rw [ite_eq_left rfl, (rsep_some (a := root) (b := base)).2 ⟨rfl, hb⟩]; rfl
  · intro h; split at h
    · cases h
    · rename_i r b hr; obtain ⟨rfl, hb⟩ := rsep_some.1 hr
      split at h
      · rename_i q; subst q; cases hr' : rsep r with
        | none => rw [hr'] at h; cases h
        | some p => obtain ⟨a', b'⟩ := p; rw [hr'] at h; cases h; obtain ⟨rfl, hb'⟩ := rsep_some.1 hr'; exact ⟨b', hb', .inr rfl⟩
      · rename_i q; cases h; exact ⟨b, hb, .inl ⟨q, rfl⟩⟩
theorem shadow_iff {N : MEnv O E S} {origin s y} : ShadowAt N origin s y ↔ Gives (shadowing_ N origin) s y := by
  refine opt_iff gives_pure fun o => if_iff gives_pure (if_iff gives_fail ?_)
  have bool : ∀ {P : Prop} {b : Bool} {p : L E S Bool}, (P ↔ b = true) → (∀ y, y = (.ok b, s) ↔ Gives p s y) → (((P → y = (.ok true, s)) ∧ (¬P → y = (.ok false, s))) ↔ Gives p s y) := fun {P b p} h g => by
    rw [← g]; cases b
    · simp only [Bool.false_eq_true, iff_false] at h; simp [h]
    · simp only [iff_true] at h; simp [h]
  unfold Shadows; simp only [root_iff]
  cases hr : rootOf ((N.chars o).getD []) with
  | none => dsimp only; exact bool (b := false) (by simp) fun _ => gives_pure
  | some root => dsimp only; cases hp : N.sysPath0 with
    | none => dsimp only; exact bool (b := false) (by simp) fun _ => gives_pure
    | some p =>
      dsimp only
      by_cases e : p = []
      · cases hc : N.cwd s with
        | none => refine bool (b := false) (by simp [e]) fun y => ?_; rw [withS_iff, ite_eq_left e, hc]; exact gives_pure
        | some d => refine bool (b := d == root) (by simp [e]) fun y => ?_; rw [withS_iff, ite_eq_left e, hc]; exact gives_pure
      · refine bool (b := p == root) (by simp [e]) fun y => ?_; rw [withS_iff, ite_eq_right e]; exact gives_pure

/-! ### An entry of a dictionary that may be a lazy import -/
/-- One that is being resolved counts as missing; another one is resolved. -/
def ItemAt (N : MEnv O E S) (dict name : O) (s : S) (y : Res E S (Option O)) : Prop :=
  Ask (N.getItem dict name s) y fun v s => Opt v (y = (.ok none, s)) fun v =>
    (¬N.isLazy v = true → y = (.ok (some v), s)) ∧ (¬¬N.isLazy v = true → (N.resolving v s = true → y = (.ok none, s)) ∧ (¬N.resolving v s = true → Out (N.reify v name dict s) y some))
theorem item_iff {N : MEnv O E S} {dict name s y} : ItemAt N dict name s y ↔ Gives (resolvedItem_ N dict name) s y :=
  ask_iff fun _ _ => opt_iff gives_pure fun _ => if_iff gives_pure (by refine Iff.trans ?_ withS_iff.symm; exact if_iff gives_pure out_bind)

/-! ### The attribute -/
/-- The list of the names of the standard library is looked at for a module that may hide another one; it counts when it is a set. -/
def KnownAt (N : MEnv O E S) (shadow : Bool) (modName : O) (s : S) (y : Res E S Bool) : Prop :=
  (shadow = true → Ask (N.sysAttr "stdlib_module_names" s) y fun l s => Opt l (y = (.ok false, s)) fun l => (N.isAnySet l = true → Out (N.contains l modName s) y id) ∧ (¬N.isAnySet l = true → y = (.ok false, s))) ∧
  (¬shadow = true → y = (.ok false, s))
theorem known_iff {N : MEnv O E S} {shadow mn s y} : KnownAt N shadow mn s y ↔ Gives (stdlib_ N shadow mn) s y :=
  if_iff (ask_iff fun _ _ => opt_iff gives_pure fun _ => if_iff out_one gives_pure) gives_pure
/-- The AttributeError for a name that nothing gives -/
def MissingAt (N : MEnv O E S) (md name : O) (s : S) (y : Res E S α) : Prop :=
  let err := fun t s => y = (.error (.new "AttributeError" t), s)
  let n := txt N name
  Ask (N.getItem md (N.id "__name__") s) y fun v s => Opt (v.filter fun x => (N.chars x).isSome) (err s!"module has no attribute '{n}'" s) fun mn =>
    let m := txt N mn
    Ask (N.getItem md (N.id "__spec__") s) y fun v s => Opt v (err s!"module '{m}' has no attribute '{n}'" s) fun spec =>
      Behind (OriginAt N spec s) y fun origin s => Behind (ShadowAt N origin s) y fun shadow s => Behind (KnownAt N shadow mn s) y fun known s =>
        let o := (origin.map (txt N)).getD ""
        (known = true → err s!"module '{m}' has no attribute '{n}' (consider renaming '{o}' since it has the same name as the standard library module named '{m}' and prevents importing that standard library module)" s) ∧
        (¬known = true → Behind (FlagAt N "_initializing" N.isTrue (some spec) s) y fun i s =>
          (i = true → (shadow = true → err s!"module '{m}' has no attribute '{n}' (consider renaming '{o}' if it has the same name as a library you intended to import)" s) ∧
            (¬shadow = true → (origin.isSome = true → err s!"partially initialized module '{m}' from '{o}' has no attribute '{n}' (most likely due to a circular import)" s) ∧
              (¬origin.isSome = true → err s!"partially initialized module '{m}' has no attribute '{n}' (most likely due to a circular import)" s))) ∧
          (¬i = true → Behind (FlagAt N "_uninitialized_submodules" (N.contains · name) (some spec) s) y fun u s =>
            (u = true → err s!"cannot access submodule '{n}' of module '{m}' (most likely due to a circular import)" s) ∧ (¬u = true → err s!"module '{m}' has no attribute '{n}'" s)))
theorem missing_iff {N : MEnv O E S} {md name s} {y : Res E S α} : MissingAt N md name s y ↔ Gives (missing_ N md name) s y := by
  unfold MissingAt missing_; dsimp only
  refine ask_iff fun v s => opt_iff gives_fail fun mn => ask_iff fun v s => opt_iff gives_fail fun spec => ?_
  refine behind_iff (fun _ => origin_iff) fun origin s => behind_iff (fun _ => shadow_iff) fun shadow s => behind_iff (fun _ => known_iff) fun known s => ?_
  refine if_iff gives_fail (behind_iff (fun _ => flag_iff) fun i s => if_iff (if_iff gives_fail (if_iff gives_fail gives_fail)) (behind_iff (fun _ => flag_iff) fun u s => if_iff gives_fail gives_fail))
/-- What the lookup finds: a lazy import is resolved, but with suppress one that is being resolved is no attribute. -/
def FoundAt (N : MEnv O E S) (md name : O) (suppress : Bool) (a : O) (s : S) (y : Res E S (Option O)) : Prop :=
  (¬N.isLazy a = true → y = (.ok (some a), s)) ∧ (¬¬N.isLazy a = true → (suppress = true ∧ N.resolving a s = true → y = (.ok none, s)) ∧ (¬(suppress = true ∧ N.resolving a s = true) → Out (N.reify a name md s) y some))
theorem found_iff {N : MEnv O E S} {md name suppress a s y} : FoundAt N md name suppress a s y ↔ Gives (found_ N md name suppress a) s y :=
  if_iff gives_pure (by refine Iff.trans ?_ withS_iff.symm; exact if_iff gives_pure out_bind)
/-- `__getattr__` of the dictionary is called with the name; without one the name is missing. -/
def FallbackAt (N : MEnv O E S) (md name : O) (suppress : Bool) (s : S) (y : Res E S (Option O)) : Prop :=
  Behind (ItemAt N md (N.id "__getattr__") s) y fun f s => Opt f ((suppress = true → y = (.ok none, s)) ∧ (¬suppress = true → MissingAt N md name s y)) fun f =>
    Try (N.call f [name] s) (fun e s => (suppress = true ∧ N.isAttrErr e = true → y = (.ok none, s)) ∧ (¬(suppress = true ∧ N.isAttrErr e = true) → y = (.error (.out e), s))) fun r s => y = (.ok (some r), s)
theorem fallback_iff {N : MEnv O E S} {md name suppress s y} : FallbackAt N md name suppress s y ↔ Gives (fallback_ N md name suppress) s y :=
  behind_iff (fun _ => item_iff) fun _ _ => opt_iff (if_iff gives_pure missing_iff) fun _ => try_iff (fun _ _ => if_iff gives_pure gives_throw) fun _ _ => gives_pure
/-- A lazy submodule is loaded; when it is gone by then, the dictionary is asked again, unless a data or other descriptor of a subclass has raised. -/
def UnfoundAt (N : MEnv O E S) (m name : O) (suppress : Bool) (s : S) (y : Res E S (Option O)) : Prop :=
  Ask (N.lazySub m name suppress s) y fun r s => Opt r.1
    (let again := r.2 = true ∧ (N.exact m = true ∨ ∀ d, N.typeLookup m name s = some d → N.hasGet d = false)
     (again → Ask (N.getItem (N.dictOf m) name s) y fun v s => Opt v (FallbackAt N (N.dictOf m) name suppress s y) fun a => FoundAt N (N.dictOf m) name suppress a s y) ∧
     (¬again → FallbackAt N (N.dictOf m) name suppress s y)) fun a => y = (.ok (some a), s)
theorem unfound_iff {N : MEnv O E S} {m name suppress s y} : UnfoundAt N m name suppress s y ↔ Gives (unfound_ N m name suppress) s y := by
  refine ask_iff fun r s => opt_iff ?_ fun _ => gives_pure
  refine Iff.trans ?_ withS_iff.symm; dsimp only
  rw [show (r.2 = true ∧ (N.exact m = true ∨ ∀ d, N.typeLookup m name s = some d → N.hasGet d = false)) ↔ (r.2 && (N.exact m || match N.typeLookup m name s with | some d => !N.hasGet d | none => true)) = true by
    cases N.typeLookup m name s <;> simp]
  exact if_iff (ask_iff fun _ _ => opt_iff fallback_iff fun _ => found_iff) fallback_iff
/-- With suppress an AttributeError is no exception but the answer `none`; every other exception comes out. -/
def GetAt (N : MEnv O E S) (m name : O) (suppress : Bool) (s : S) (y : Res E S (Option O)) : Prop :=
  let found := fun a s => FoundAt N (N.dictOf m) name suppress a s y
  (suppress = true → Ask (N.genericOpt m name s) y fun a s => Opt a (UnfoundAt N m name suppress s y) fun a => found a s) ∧
  (¬suppress = true → Try (N.generic m name s) (fun e s => (¬N.isAttrErr e = true → y = (.error (.out e), s)) ∧ (¬¬N.isAttrErr e = true → UnfoundAt N m name suppress s y)) found)
theorem get_iff {N : MEnv O E S} {m name suppress s y} : GetAt N m name suppress s y ↔ Gives (getattro_ N m name suppress) s y :=
  if_iff (ask_iff fun _ _ => opt_iff unfound_iff fun _ => found_iff) (try_iff (fun _ _ => if_iff gives_throw unfound_iff) fun _ _ => found_iff)

/-! ### One conjunct for each function -/
structure Fns where
  initializing : ∀ {O E S : Type}, MEnv O E S → Option O → L E S Bool
  uninitialized : ∀ {O E S : Type}, MEnv O E S → Option O → O → L E S Bool
  fileOrigin : ∀ {O E S : Type}, MEnv O E S → O → L E S (Option O)
  shadowing : ∀ {O E S : Type}, MEnv O E S → Option O → L E S Bool
  resolvedItem : ∀ {O E S : Type}, MEnv O E S → O → O → L E S (Option O)
  getattro : ∀ {O E S : Type}, MEnv O E S → O → O → Bool → L E S (Option O)
  getattr : ∀ {O E S : Type}, MEnv O E S → O → O → L E S (Option O)
def fns : Fns := ⟨initializing_, uninitialized_, fileOrigin_, shadowing_, resolvedItem_, getattro_, getattr_⟩
def SpecLaw (F : Fns) : Prop := ∀ (O E S : Type) (N : MEnv O E S) (s : S),
  (∀ spec y, FlagAt N "_initializing" N.isTrue spec s y ↔ Gives (F.initializing N spec) s y) ∧
  (∀ spec name y, FlagAt N "_uninitialized_submodules" (N.contains · name) spec s y ↔ Gives (F.uninitialized N spec name) s y) ∧
  (∀ spec y, OriginAt N spec s y ↔ Gives (F.fileOrigin N spec) s y) ∧
  ∀ origin y, ShadowAt N origin s y ↔ Gives (F.shadowing N origin) s y
def SpecLaws : Prop := SpecLaw fns
theorem specLaws : SpecLaws := fun _ _ _ _ _ => ⟨fun _ _ => flag_iff, fun _ _ _ => flag_iff, fun _ _ => origin_iff, fun _ _ => shadow_iff⟩
def GetLaw (F : Fns) : Prop := ∀ (O E S : Type) (N : MEnv O E S) (s : S),
  (∀ dict name y, ItemAt N dict name s y ↔ Gives (F.resolvedItem N dict name) s y) ∧
  (∀ m name suppress y, GetAt N m name suppress s y ↔ Gives (F.getattro N m name suppress) s y) ∧
  ∀ m name y, GetAt N m name false s y ↔ Gives (F.getattr N m name) s y
def GetLaws : Prop := GetLaw fns
theorem getLaws : GetLaws := fun _ _ _ _ _ => ⟨fun _ _ _ => item_iff, fun _ _ _ _ => get_iff, fun _ _ _ => get_iff⟩
end PyLean.CoreLibs.Mobj
