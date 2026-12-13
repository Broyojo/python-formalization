import PyLean.CoreLibs.EnumDC.EnumTypeG2
import PyLean.CoreLibs.EnumDC.EnumG2Props
import PyLean.CoreLibs.EnumDC.EnumObjProps

/-!
Whole-body theorems for the `EnumType` methods of `EnumTypeG2.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

theorem mem_foldl_setAdd (l : List (List Char)) : ∀ (acc : List (List Char)) (x : List Char),
    x ∈ l.foldl setAdd acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil => intro acc x; simp
  | cons y ys ih =>
    intro acc x
    have hs : x ∈ setAdd acc y ↔ x ∈ acc ∨ x = y := by
      unfold setAdd
      by_cases h : acc.contains y = true
      · simp only [h, ↓reduceIte]
        constructor
        · exact fun hx => .inl hx
        · rintro (hx | hx)
          · exact hx
          · subst hx; exact List.contains_iff_mem.1 h
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
    simp only [List.foldl_cons, ih, hs, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

theorem mem_setAdd (acc : List (List Char)) (x y : List Char) : x ∈ setAdd acc y ↔ x ∈ acc ∨ x = y := by
  have := mem_foldl_setAdd [y] acc x
  simpa using this

/-! ### `EnumType.__repr__` -/

/-- `EnumType.__repr__(cls)`, every class name: `<flag 'Name'>` for a `Flag` subclass once `Flag` exists, `<enum
'Name'>` otherwise (an `Enum` class, or any class while enum.py runs), the name written as `repr` writes a `str`. -/
def EnumTypeReprExact : Prop :=
  ∀ (fd f : Bool) (name : List Char),
    enumTypeRepr fd f name =
      (if fd = true ∧ f = true then "<flag ".toList else "<enum ".toList) ++ strRepr name ++ ">".toList

theorem enumTypeReprExact_proven : EnumTypeReprExact := by
  intro fd f name
  cases fd <;> cases f <;> rfl

/-! ### `EnumType.__dir__` -/

/-- The set `interesting` of `EnumType.__dir__` after :783-793, for the member names `ms` and the test `ownNew` of
:790. -/
def typeDirSet (ms : List (List Char)) (ownNew : Bool) : List (List Char) :=
  setAdd (if ownNew then setAdd ((typeDirBase ++ ms).foldl setAdd []) "__new__".toList
    else (typeDirBase ++ ms).foldl setAdd []) "__init_subclass__".toList

theorem mem_typeDirSet (ms : List (List Char)) (b : Bool) (x : List Char) : x ∈ typeDirSet ms b ↔
    x ∈ typeDirBase ∨ x ∈ ms ∨ (b = true ∧ x = "__new__".toList) ∨ x = "__init_subclass__".toList := by
  rw [typeDirSet, mem_setAdd]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_foldl_setAdd, List.not_mem_nil, false_or, List.mem_append,
      false_and]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
  · simp only [↓reduceIte, mem_setAdd, mem_foldl_setAdd, List.not_mem_nil, false_or, List.mem_append, true_and]
    constructor
    · rintro (((h | h) | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rintro (h | h | h | h)
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h

/-- `EnumType.__dir__(cls)`, every outcome, the lookups in source order, each one's exception going out with the state
it left: first the member names (`list(cls._member_map_.keys())`, aliases included, for a `Flag`; `cls._member_names_`
otherwise), then `cls._new_member_`, then `cls.__init_subclass__` (looked up even though the identity test of :792
always holds, since `object.__init_subclass__` is a new bound method), then `cls._member_type_`, then, for a mixed-in
type, `dir(member_type)`. On success the result is the strictly increasing (code-point order) list of the distinct
names of the ten fixed dunders, the member names, `'__new__'` when `_new_member_` is not `object.__new__`,
`'__init_subclass__'`, and the names `dir(member_type)` gave when `_member_type_` is not `object`; the state is the one
the last lookup left. -/
def EnumTypeDirExact : Prop :=
  ∀ (v : TypeDirView σ O) (s : σ),
    (∀ e s1, (if v.isFlag then v.memberMapKeys else v.memberNames) s = .error e s1 →
      enumTypeDir v s = .error e s1) ∧
    ∀ ms s1, (if v.isFlag then v.memberMapKeys else v.memberNames) s = .ok ms s1 →
    (∀ e s2, v.newMember s1 = .error e s2 → enumTypeDir v s = .error e s2) ∧
    ∀ nm s2, v.newMember s1 = .ok nm s2 →
    (∀ e s3, v.initSubclass s2 = .error e s3 → enumTypeDir v s = .error e s3) ∧
    ∀ i s3, v.initSubclass s2 = .ok i s3 →
    (∀ e s4, v.memberType s3 = .error e s4 → enumTypeDir v s = .error e s4) ∧
    ∀ mt s4, v.memberType s3 = .ok mt s4 →
    (v.isObject mt = true → ∃ L, enumTypeDir v s = .ok L s4 ∧ L.Pairwise (fun a b => strLt a b = true) ∧
      ∀ x, x ∈ L ↔ x ∈ typeDirBase ∨ x ∈ ms ∨ (v.isObjectNew nm = false ∧ x = "__new__".toList) ∨
        x = "__init_subclass__".toList) ∧
    (v.isObject mt = false →
      (∀ e s5, v.dir mt s4 = .error e s5 → enumTypeDir v s = .error e s5) ∧
      ∀ d s5, v.dir mt s4 = .ok d s5 → ∃ L, enumTypeDir v s = .ok L s5 ∧
        L.Pairwise (fun a b => strLt a b = true) ∧
        ∀ x, x ∈ L ↔ x ∈ d ∨ x ∈ typeDirBase ∨ x ∈ ms ∨ (v.isObjectNew nm = false ∧ x = "__new__".toList) ∨
          x = "__init_subclass__".toList)

theorem enumTypeDirExact_proven : @EnumTypeDirExact σ O := by
  intro v s
  have hint : ∀ ms nm x, x ∈ typeDirSet ms (!v.isObjectNew nm) ↔ x ∈ typeDirBase ∨ x ∈ ms ∨
      (v.isObjectNew nm = false ∧ x = "__new__".toList) ∨ x = "__init_subclass__".toList := by
    intro ms nm x
    rw [mem_typeDirSet]
    cases v.isObjectNew nm <;> simp
  refine ⟨fun e s1 h => ?_, fun ms s1 h1 => ⟨fun e s2 h => ?_, fun nm s2 h2 => ⟨fun e s3 h => ?_,
    fun i s3 h3 => ⟨fun e s4 h => ?_, fun mt s4 h4 => ⟨fun ho => ?_, fun ho => ⟨fun e s5 h => ?_,
    fun d s5 h5 => ?_⟩⟩⟩⟩⟩⟩
  · simp only [enumTypeDir, typeDirMembers, bind_apply, h]
  · simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h]
  · simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h2, h]
  · simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h2, h3, h]
  · refine ⟨sortedSet (typeDirSet ms (!v.isObjectNew nm)), ?_, (sortedSet_spec _).1,
      fun x => ((sortedSet_spec _).2 x).trans (hint ms nm x)⟩
    simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h2, h3, h4, ho, ↓reduceIte, pure_apply]; rfl
  · simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h2, h3, h4, ho, Bool.false_eq_true, ↓reduceIte, h]
  · refine ⟨sortedSet (d.foldl setAdd [] ++ typeDirSet ms (!v.isObjectNew nm)), ?_, (sortedSet_spec _).1,
      fun x => ?_⟩
    · simp only [enumTypeDir, typeDirMembers, bind_apply, h1, h2, h3, h4, ho, Bool.false_eq_true, ↓reduceIte, h5,
        pure_apply]; rfl
    · rw [(sortedSet_spec _).2 x, List.mem_append, mem_foldl_setAdd, hint ms nm x]
      simp

/-! ### `EnumType.__members__` -/

/-- `EnumType.__members__`, every outcome: the lookup of `cls._member_map_` runs first and its exception goes out; a
list, a tuple or a non-mapping is the `TypeError` of `mappingproxy_check_mapping` naming its type; otherwise the result
is a `mappingproxy` over that very object (no copy), with the state the lookup left. Indexing the proxy in any later
state is `PyObject_GetItem` on that object in that state, so the view is live (an alias `_add_member_` adds later is
seen), and item assignment is the read-only `mappingproxy` `TypeError`. -/
def MembersExact : Prop :=
  ∀ (memberMap : PyS σ O) (isMapping : O → Bool) (tpName : O → String) (s : σ),
    (∀ e s1, memberMap s = .error e s1 → enumMembers memberMap isMapping tpName s = .error e s1) ∧
    (∀ m s1, memberMap s = .ok m s1 →
      (isMapping m = true → enumMembers memberMap isMapping tpName s = .ok ⟨m⟩ s1) ∧
      (isMapping m = false → enumMembers memberMap isMapping tpName s =
        .error (.typeError ("mappingproxy() argument must be a mapping, not " ++ tpName m)) s1)) ∧
    (∀ (getitem : O → O → PyS σ O) (p : ProxyObj O) (k : O) (s' : σ),
      p.getItem getitem k s' = getitem p.mapping k s') ∧
    (∀ (p : ProxyObj O) (k w : O) (s' : σ),
      p.setItem k w s' = .error (.typeError "'mappingproxy' object does not support item assignment") s')

theorem membersExact_proven : @MembersExact σ O := by
  intro memberMap isMapping tpName s
  refine ⟨fun e s1 h => ?_, fun m s1 h => ⟨fun hm => ?_, fun hm => ?_⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · simp only [enumMembers, bind_apply, h]
  · simp only [enumMembers, bind_apply, h, mappingProxyNew, hm, ↓reduceIte, pure_apply]
  · simp only [enumMembers, bind_apply, h, mappingProxyNew, hm, Bool.false_eq_true, ↓reduceIte, throw_apply]

/-! ### `EnumType.__signature__` -/

/-- `EnumType.__signature__`, for every class body with distinct names: a class with members has the signature
`(*values)`, and calling it with any arguments looks a value up (`EnumType.__call__`); a class without members (an empty
body) has `(new_class_name, /, names, *, module=None, qualname=None, type=None, start=1, boundary=None)`, the
functional API that the call then goes to. -/
def SignatureExact : Prop :=
  ∀ body : List (Name × EV), (body.map Prod.fst).Nodup → ∃ c, ({} : EClass).build body = .ok c ∧
    (body ≠ [] → sigText (enumSignature (!c.memberNames.isEmpty)) = "(*values)" ∧
      ∀ (o : Ops EV) (self : Option Name) (a : Atom) (kw : CallKw) (miss : MissingRet),
        enumCallG o c self a [] kw miss = (c.toG.enumNew o self (.atom a) false miss).map .member) ∧
    (body = [] → sigText (enumSignature (!c.memberNames.isEmpty)) =
        "(new_class_name, /, names, *, module=None, qualname=None, type=None, start=1, boundary=None)" ∧
      ∀ (o : Ops EV) (self : Option Name) (a b : Atom) (r : List Atom) (kw : CallKw) (miss : MissingRet),
        enumCallG o c self a (b :: r) kw miss = .ok (.create a (some b) kw))

theorem signatureExact_proven : SignatureExact := by
  intro body hn
  obtain ⟨c, hc, h1, -, -, -, hnames, -, -, -, hkeys⟩ := memberRoundTrip_proven body hn
  refine ⟨c, hc, fun hne => ?_, fun he => ?_⟩
  · obtain ⟨⟨n, v⟩, hp⟩ : ∃ p, p ∈ body := by
      cases body with
      | nil => exact absurd rfl hne
      | cons p _ => exact ⟨p, by simp⟩
    obtain ⟨m, hm, -, -, -⟩ := h1 n v hp
    have hmn : m ∈ c.memberNames := (hnames m).2 ⟨v, hm⟩
    have hne' : c.memberNames.isEmpty = false := by
      cases h : c.memberNames with
      | nil => rw [h] at hmn; simp at hmn
      | cons _ _ => rfl
    have hmm : c.memberMap.isEmpty = false := by
      have : (c.memberMap.lookup n).isSome = true := (hkeys n).2 (List.mem_map.2 ⟨(n, v), hp, rfl⟩)
      cases h : c.memberMap with
      | nil => rw [h] at this; simp at this
      | cons _ _ => rfl
    refine ⟨by rw [hne']; rfl, fun o self a kw miss => (enumCallRules_proven o c self a a [] kw 0 miss).1 hmm |>.2⟩
  · subst he
    have hc' : c = {} := by
      simp only [EClass.build] at hc
      exact (Except.ok.inj hc).symm
    subst hc'
    refine ⟨rfl, fun o self a b r kw miss => ((enumCallRules_proven o {} self a b r kw 0 miss).2 rfl).1⟩

/-! ### `_check_for_existing_members_` -/

/-- A base that stops `_check_for_existing_members_`: an enum class with members. -/
def offending (g : CG C O) (b : C) : Prop := g.isEnum b = true ∧ g.hasMembers b = true

/-- `EnumType._check_for_existing_members_(class_name, bases)`, every outcome, for every class graph and `repr`: with no
enum class with members in the `__mro__` of any base it returns `None` without running anything; otherwise the first
such class in the order of the loops (bases in order, each base's `__mro__` in order) is the one reported: its `repr`
runs, then `TypeError("<enum 'class_name'> cannot extend " + repr(base))`. -/
def CheckExistingExact : Prop :=
  ∀ (g : CG C O) (clsRepr : C → PyS σ (List Char)) (className : List Char) (bases : List C) (s : σ),
    ((∀ ch ∈ bases, ∀ b ∈ g.mro ch, ¬ offending g b) → checkExisting g clsRepr className bases s = .ok () s) ∧
    (∀ pre ch post pre' b post', bases = pre ++ ch :: post → (∀ c ∈ pre, ∀ x ∈ g.mro c, ¬ offending g x) →
      g.mro ch = pre' ++ b :: post' → (∀ x ∈ pre', ¬ offending g x) → offending g b →
      checkExisting g clsRepr className bases s = andThen (clsRepr b s) (fun r s1 =>
        .error (.typeError (String.ofList ("<enum ".toList ++ strRepr className ++ "> cannot extend ".toList ++ r))) s1))

theorem checkChain_clean (g : CG C O) (clsRepr : C → PyS σ (List Char)) (className : List Char) (s : σ) :
    ∀ l : List C, (∀ x ∈ l, ¬ offending g x) → checkChain g clsRepr className l s = .ok () s
  | [], _ => rfl
  | b :: rest, h => by
    have hb : (g.isEnum b && g.hasMembers b) = false := by
      have := h b (by simp)
      unfold offending at this
      cases h1 : g.isEnum b <;> cases h2 : g.hasMembers b <;> simp_all
    simp only [checkChain, hb, Bool.false_eq_true, ↓reduceIte]
    exact checkChain_clean g clsRepr className s rest (fun x hx => h x (by simp [hx]))

theorem checkChain_hit (g : CG C O) (clsRepr : C → PyS σ (List Char)) (className : List Char) (s : σ) (b : C)
    (post' : List C) (hb : offending g b) : ∀ pre' : List C, (∀ x ∈ pre', ¬ offending g x) →
    checkChain g clsRepr className (pre' ++ b :: post') s = cannotExtend clsRepr className b s
  | [], _ => by
    have : (g.isEnum b && g.hasMembers b) = true := by unfold offending at hb; simp [hb.1, hb.2]
    simp only [List.nil_append, checkChain, this, ↓reduceIte]
  | x :: rest, h => by
    have hx : (g.isEnum x && g.hasMembers x) = false := by
      have := h x (by simp)
      unfold offending at this
      cases h1 : g.isEnum x <;> cases h2 : g.hasMembers x <;> simp_all
    simp only [List.cons_append, checkChain, hx, Bool.false_eq_true, ↓reduceIte]
    exact checkChain_hit g clsRepr className s b post' hb rest (fun y hy => h y (by simp [hy]))

theorem checkExistingExact_proven : @CheckExistingExact σ C O := by
  intro g clsRepr className bases s
  refine ⟨fun h => ?_, fun pre ch post pre' b post' hb hpre hm hpre' hoff => ?_⟩
  · induction bases with
    | nil => rfl
    | cons ch rest ih =>
      simp only [checkExisting, bind_apply, checkChain_clean g clsRepr className s _ (h ch (by simp))]
      exact ih (fun c hc => h c (by simp [hc]))
  · subst hb
    induction pre with
    | nil =>
      simp only [List.nil_append, checkExisting, bind_apply, hm, checkChain_hit g clsRepr className s b post' hoff pre'
        hpre', cannotExtend, andThen]
      cases clsRepr b s <;> rfl
    | cons c rest ih =>
      simp only [List.cons_append, checkExisting, bind_apply,
        checkChain_clean g clsRepr className s _ (hpre c (by simp))]
      exact ih (fun c' hc => hpre c' (by simp [hc]))

/-! ### `_find_data_type_` and `_get_mixins_` -/

/-- `EnumType._find_data_type_` and `_get_mixins_`, every outcome. `_find_data_type_`: for each base, its `__mro__` is
scanned in order: `object` is skipped; an enum class adds its `_member_type_` and ends the scan when that is not `object`
and is skipped otherwise; a class whose `__dict__` has `__new__` or `__dataclass_fields__` adds the first plain class
seen before it in this scan (or itself) and ends the scan; any other class becomes that first plain class if none was
seen. The added types form a set by identity: none gives `None`, one gives it, more run the set's `repr` and raise
`TypeError`. `_get_mixins_`: no bases gives `(object, Enum)`; a last base that is not an enum class is the `TypeError`
"new enumerations should be created as ..." before anything is scanned; otherwise `(data type or object, last base)`. -/
def DataTypeExact : Prop :=
  ∀ (g : CG C O) (setRepr : List C → PyS σ (List Char)) (className : List Char) (bases : List C) (s : σ),
    (∀ cand dts, dtChain g cand [] dts = dts) ∧
    (∀ cand b rest dts, dtChain g cand (b :: rest) dts =
      if g.isObject b = true then dtChain g cand rest dts
      else if g.isEnum b = true then
        (if g.isObject (g.memberType b) = false then (if g.memberType b ∈ dts then dts else dts ++ [g.memberType b])
         else dtChain g cand rest dts)
      else if g.inDict b kNew = true ∨ g.inDict b kDcFields = true then
        (if cand.getD b ∈ dts then dts else dts ++ [cand.getD b])
      else dtChain g (some (cand.getD b)) rest dts) ∧
    (dtLoop g [] bases).Nodup ∧
    (dtLoop g [] bases = [] → findDataType g setRepr className bases s = .ok none s) ∧
    (∀ t, dtLoop g [] bases = [t] → findDataType g setRepr className bases s = .ok (some t) s) ∧
    (∀ a b r, dtLoop g [] bases = a :: b :: r → findDataType g setRepr className bases s =
      andThen (setRepr (a :: b :: r) s) (fun t s1 => .error (.typeError (String.ofList
        ("~too many data types for ".toList ++ strRepr className ++ ": ".toList ++ t))) s1)) ∧
    (∀ (objectC enumC : C), getMixins g setRepr objectC enumC className [] s = .ok (objectC, enumC) s) ∧
    (∀ (objectC enumC : C) (first : C), bases.getLast? = some first → g.isEnum first = false →
      getMixins g setRepr objectC enumC className bases s = .error (.typeError
        "new enumerations should be created as `EnumName([mixin_type, ...] [data_type,] enum_type)`") s) ∧
    (∀ (objectC enumC : C) (first : C), bases.getLast? = some first → g.isEnum first = true →
      getMixins g setRepr objectC enumC className bases s =
        andThen (findDataType g setRepr className bases s) (fun t s1 => .ok (t.getD objectC, first) s1))

theorem clsAdd_nodup (s : List C) (x : C) (h : s.Nodup) : (clsAdd s x).Nodup := by
  unfold clsAdd
  split
  · exact h
  · rename_i hx
    refine List.nodup_append.2 ⟨h, by simp, ?_⟩
    intro a ha b hb hab
    simp at hb; subst hb; subst hab; exact hx ha

theorem dtChain_nodup (g : CG C O) : ∀ (cand : Option C) (l dts : List C), dts.Nodup → (dtChain g cand l dts).Nodup
  | _, [], _, h => h
  | cand, b :: rest, dts, h => by
    unfold dtChain
    split
    · exact dtChain_nodup g cand rest dts h
    · split
      · split
        · exact clsAdd_nodup _ _ h
        · exact dtChain_nodup g cand rest dts h
      · split
        · exact clsAdd_nodup _ _ h
        · exact dtChain_nodup g _ rest dts h

theorem dtLoop_nodup (g : CG C O) : ∀ (dts bases : List C), dts.Nodup → (dtLoop g dts bases).Nodup
  | _, [], h => h
  | dts, chain :: rest, h => dtLoop_nodup g _ rest (dtChain_nodup g none _ dts h)

theorem dataTypeExact_proven : @DataTypeExact σ C O _ := by
  intro g setRepr className bases s
  refine ⟨fun _ _ => rfl, fun cand b rest dts => ?_, dtLoop_nodup g [] bases List.nodup_nil, fun h => ?_,
    fun t h => ?_, fun a b r h => ?_, fun _ _ => rfl, fun objectC enumC first hl he => ?_,
    fun objectC enumC first hl he => ?_⟩
  · rw [dtChain]
    by_cases h1 : g.isObject b = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : g.isEnum b = true
      · simp only [h2, ↓reduceIte, clsAdd]
        by_cases h3 : g.isObject (g.memberType b) = true
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
        · simp only [h3, Bool.not_false, ↓reduceIte, Bool.not_eq_true, Bool.eq_false_iff.2 h3]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, clsAdd]
        by_cases h4 : g.inDict b kNew = true
        · simp only [h4, Bool.true_or, ↓reduceIte, true_or]
        · by_cases h5 : g.inDict b kDcFields = true
          · simp only [h5, Bool.or_true, ↓reduceIte, or_true]
          · simp only [Bool.eq_false_iff.2 h4, Bool.eq_false_iff.2 h5, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
              or_self]
  · simp only [findDataType, h]; rfl
  · simp only [findDataType, h]; rfl
  · simp only [findDataType, h, bind_apply, andThen]
    cases setRepr (a :: b :: r) s <;> rfl
  · simp only [getMixins, hl, he, Bool.not_false, ↓reduceIte]; rfl
  · simp only [getMixins, hl, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_apply, andThen]
    cases findDataType g setRepr className bases s <;> rfl

/-! ### `_find_data_repr_` -/

/-- `EnumType._find_data_repr_(class_name, bases)`, every outcome: the bases in order, each `__mro__` in order,
`object` skipped; the first class that is an enum class gives its `_value_repr_`; the first that defines `__repr__` in
its own `__dict__` gives `_dataclass_repr` when it also has `__dataclass_fields__` and `__dataclass_params__` and the
params' `repr` is true (that read runs, and its exception goes out), and its own `__repr__` otherwise; a chain without
either goes on to the next base; no such class gives `None`. -/
def DataReprExact : Prop :=
  ∀ (g : CG C O) (dcRepr : C → PyS σ Bool) (s : σ),
    findDataRepr g dcRepr [] s = .ok .none s ∧
    (∀ chain rest, findDataRepr g dcRepr (chain :: rest) s = andThen (drChain g dcRepr (g.mro chain) s)
      (fun r s1 => match r with
        | some r => .ok r s1
        | none => findDataRepr g dcRepr rest s1)) ∧
    drChain g dcRepr [] s = .ok none s ∧
    (∀ b rest, drChain g dcRepr (b :: rest) s =
      if g.isObject b = true then drChain g dcRepr rest s
      else if g.isEnum b = true then .ok (some (.valueRepr (g.valueRepr b))) s
      else if g.inDict b kRepr = true then
        if g.inDict b kDcFields = true ∧ g.inDict b kDcParams = true then
          andThen (dcRepr b s) (fun t s1 => .ok (some (if t then .dataclass else .own b)) s1)
        else .ok (some (.own b)) s
      else drChain g dcRepr rest s)

theorem dataReprExact_proven : @DataReprExact σ C O := by
  intro g dcRepr s
  refine ⟨rfl, fun chain rest => ?_, rfl, fun b rest => ?_⟩
  · simp only [findDataRepr, bind_apply, andThen]
    cases drChain g dcRepr (g.mro chain) s with
    | error e s1 => rfl
    | ok r s1 => cases r <;> rfl
  · rw [drChain]
    by_cases h1 : g.isObject b = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : g.isEnum b = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : g.inDict b kRepr = true
        · simp only [h3, ↓reduceIte]
          by_cases h4 : g.inDict b kDcFields = true ∧ g.inDict b kDcParams = true
          · simp only [h4.1, h4.2, Bool.and_self, ↓reduceIte, and_self, bind_apply, andThen]
            cases dcRepr b s with
            | error e s1 => rfl
            | ok t s1 => cases t <;> rfl
          · have h4' : (g.inDict b kDcFields && g.inDict b kDcParams) = false := by
              cases h5 : g.inDict b kDcFields <;> cases h6 : g.inDict b kDcParams <;> simp_all
            simp only [h4', h4, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [Bool.eq_false_iff.2 h3, Bool.false_eq_true, ↓reduceIte]

/-! ### `_find_new_` -/

/-- `EnumType._find_new_(classdict, member_type, first_enum)`, every outcome. A `__new__` in the class body is used as
it is, with `save_new` true exactly when there is a first enum; otherwise `__new_member__` and then `__new__` are looked
up on `member_type` and then on `first_enum` (`getattr` with default `None`; on `None` itself for no first enum), each
target's hash running first, and the first target that is not `None`, `None.__new__`, `object.__new__` or
`Enum.__new__` is used; none gives `object.__new__`. `use_args` is false for no first enum (nothing compared), and
otherwise true exactly when the chosen `__new__` is neither `Enum.__new__` nor `object.__new__` (identity, then the
`==` of each, in that order). Every lookup, hash and comparison runs from the state the one before left, and the first
exception goes out. -/
def FindNewExact : Prop :=
  ∀ (ne : NewEnv σ O) (memberType : O) (s : σ),
    (∀ t (hv : Int) s1, ne.hash t s = .ok hv s1 → notInSpecial ne t s = .ok (!(ne.same t ne.noneO || ne.same t ne.noneNew ||
      ne.same t ne.objectNew || ne.same t ne.enumNew)) s1) ∧
    (∀ t e s1, ne.hash t s = .error e s1 → notInSpecial ne t s = .error e s1) ∧
    (∀ method, newSearch ne method [] s = .ok none s) ∧
    (∀ method p rest, newSearch ne method (p :: rest) s = andThen (ne.getattrD p method s) (fun t s1 =>
      andThen (notInSpecial ne t s1) (fun b s2 => if b then .ok (some t) s2 else newSearch ne method rest s2))) ∧
    (∀ n, ne.same n ne.noneO = false →
      findNew ne (some n) memberType none s = .ok (n, false, false) s ∧
      ∀ fe, findNew ne (some n) memberType (some fe) s =
        andThen (inNewTuple ne n s) (fun i s1 => .ok (n, true, !i) s1)) ∧
    (∀ fe : Option O, ∀ cn : Option O, (cn = none ∨ ∃ n, cn = some n ∧ ne.same n ne.noneO = true) →
      findNew ne cn memberType fe s =
        andThen (newSearch ne kNewMember [memberType, fe.getD ne.noneO] s) (fun r s1 =>
          andThen (match r with
            | some t => .ok t s1
            | none => andThen (newSearch ne kNew [memberType, fe.getD ne.noneO] s1) (fun r2 s2 =>
                .ok (r2.getD ne.objectNew) s2)) (fun new s2 =>
          if fe.isNone then .ok (new, false, false) s2
          else andThen (inNewTuple ne new s2) (fun i s3 => .ok (new, false, !i) s3))))

theorem findNewExact_proven : @FindNewExact σ O := by
  intro ne memberType s
  refine ⟨fun t hv s1 h => ?_, fun t e s1 h => ?_, fun _ => rfl, fun method p rest => ?_, fun n hn => ⟨?_, fun fe => ?_⟩,
    fun fe cn hcn => ?_⟩
  · simp only [notInSpecial, bind_apply, h, pure_apply]
  · simp only [notInSpecial, bind_apply, h]
  · simp only [newSearch, bind_apply, andThen]
    cases ne.getattrD p method s with
    | error e s1 => rfl
    | ok t s1 =>
      simp only [bind_apply]
      cases notInSpecial ne t s1 with
      | error e s2 => rfl
      | ok b s2 => cases b <;> rfl
  · show findNewCore ne (ne.same n ne.noneO) _ _ _ s = _
    rw [hn]
    rfl
  · show findNewCore ne (ne.same n ne.noneO) _ _ _ s = _
    rw [hn]
    simp only [findNewCore, Option.getD_some, Option.isSome_some, Bool.not_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, bind_apply, pure_apply, Option.isNone_some, andThen]
    try (cases inNewTuple ne n s <;> rfl)
  · have hcore : findNew ne cn memberType fe s = findNewCore ne true cn memberType fe s := by
      rcases hcn with h | ⟨n, h, hs⟩ <;> subst h
      · rfl
      · show findNewCore ne (ne.same n ne.noneO) _ _ _ s = _
        rw [hs]
    rw [hcore]
    simp only [findNewCore, ↓reduceIte, bind_apply, andThen, Bool.not_true, Bool.and_false]
    cases h1 : newSearch ne kNewMember [memberType, fe.getD ne.noneO] s with
    | error e s1 => rfl
    | ok r s1 =>
      have hsave : (fe.isSome && !true) = false := by cases fe <;> rfl
      cases r with
      | some t =>
        cases fe with
        | none => rfl
        | some f =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_apply, bind_apply]
          try (cases inNewTuple ne t s1 <;> rfl)
      | none =>
        simp only [bind_apply]
        cases h2 : newSearch ne kNew [memberType, fe.getD ne.noneO] s1 with
        | error e s2 => rfl
        | ok r2 s2 =>
          cases fe with
          | none => cases r2 <;> rfl
          | some f =>
            cases r2 with
            | some t =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_apply, bind_apply, Option.getD_some]
              try (cases inNewTuple ne t s2 <;> rfl)
            | none =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_apply, bind_apply, Option.getD_none]
              try (cases inNewTuple ne ne.objectNew s2 <;> rfl)

/-! ### Closed statements for the registry -/

def EnumTypeDirExactAll : Prop := ∀ σ O : Type, @EnumTypeDirExact σ O
theorem enumTypeDirExactAll_proven : EnumTypeDirExactAll := fun σ O => @enumTypeDirExact_proven σ O

def MembersExactAll : Prop := ∀ σ O : Type, @MembersExact σ O
theorem membersExactAll_proven : MembersExactAll := fun σ O => @membersExact_proven σ O

def CheckExistingExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @CheckExistingExact σ C O
theorem checkExistingExactAll_proven : CheckExistingExactAll := fun σ C O _ => @checkExistingExact_proven σ C O _

def DataTypeExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @DataTypeExact σ C O _
theorem dataTypeExactAll_proven : DataTypeExactAll := fun σ C O _ => @dataTypeExact_proven σ C O _

def DataReprExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @DataReprExact σ C O
theorem dataReprExactAll_proven : DataReprExactAll := fun σ C O _ => @dataReprExact_proven σ C O _

def FindNewExactAll : Prop := ∀ (σ O : Type), @FindNewExact σ O
theorem findNewExactAll_proven : FindNewExactAll := fun σ O => @findNewExact_proven σ O

end PyLean.CoreLibs.EnumDC
