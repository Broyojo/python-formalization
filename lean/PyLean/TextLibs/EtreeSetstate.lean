import PyLean.UnicodeObj.CodecsPyModel

/-!
`Element.__setstate__` of the C `Element` with an exact dict: `element_setstate_from_Python`,
`Modules/_elementtree.c:1139-1163`, its `PyArg_ParseTupleAndKeywords` (`vgetargskeywords_impl`, `Python/getargs.c:1673-2012`) and
`element_setstate_from_attributes`, `:1048-1133`, with all five slots. `EtreeAttrib.lean` has only the attrib slot.
-/

namespace PyLean.TextLibs.Setstate

open PyLean
open PyLean.UnicodeObj.CodecsPy (cutUtf8)

/-- A key of the dict: an exact `str`, or an object that is no `str`. -/
inductive Key where
  | str (s : String)
  | other
  deriving DecidableEq, Repr

/-- The objects: `None`, `PyList_CheckExact`, the items of a `list` or of an instance of a subclass, `Element_Check`, the type's name; and
the suggestion of `_Py_CalculateSuggestions`. -/
structure Env (O : Type) where
  pyNone : O
  exactList : O → Bool
  items : O → Option (List O)
  isElement : O → Bool
  typeName : O → String
  suggest : String → Option String

/-- The element. `text` and `tail` have a mark for a list whose join is still to be made (`JOIN_SET`). `attrib` is `none` for NULL, which
reads as `{}`. Whether `extra` is there does not show. -/
structure El (O : Type) where
  tag : O
  text : O × Bool
  tail : O × Bool
  attrib : Option O
  children : List O
  deriving DecidableEq

def kwlist : List String := ["tag", "attrib", "text", "tail", "_children"]

variable {O : Type}

/-- The loop over `kwlist`, `getargs.c:1759-1893`: it ends as soon as every item of the dict has been taken. -/
def scan : List String → List (Key × O) → Nat → List (Option O) × Nat
  | [], _, nk => ([], nk)
  | n :: ns, d, nk =>
    if nk = 0 then (List.replicate (ns.length + 1) none, 0)
    else match d.lookup (.str n) with
      | some v => let r := scan ns d (nk - 1); (some v :: r.1, r.2)
      | none => let r := scan ns d nk; (none :: r.1, r.2)

/-- `match` at `:1955-1965`. -/
def known : Key → Bool
  | .str s => kwlist.contains s
  | .other => false

def unexpected (E : Env O) (s : String) : PyExc :=
  match E.suggest s with
  | some t => .typeError s!"this function got an unexpected keyword argument '{s}'. Did you mean '{t}'?"
  | none => .typeError s!"this function got an unexpected keyword argument '{s}'"

/-- The parsing of the dict: five values or NULL. -/
def parseState (E : Env O) (d : List (Key × O)) : Py (List (Option O)) :=
  if d.length > 5 then .error (.typeError s!"function takes at most 5 keyword arguments ({d.length} given)")
  else
    let (vs, nk) := scan kwlist d d.length
    if nk > 0 then
      match d.find? fun p => !known p.1 with
      | some (.other, _) => .error (.typeError "keywords must be strings")
      | some (.str s, _) => .error (unexpected E s)
      | none => .error (.typeError "invalid keyword argument for this function")
    else .ok vs

/-- `text ? JOIN_SET(text, PyList_CheckExact(text)) : Py_None`, `_elementtree.c:1067`, `:1071`. -/
def joined (E : Env O) : Option O → O × Bool
  | some v => (v, E.exactList v)
  | none => (E.pyNone, false)

/-- The loop over the children, `:1108-1117`: how many were stored, and the first object that is no Element. -/
def copyChildren (E : Env O) : List O → List O × Option O
  | [] => ([], none)
  | c :: l => if E.isElement c then let r := copyChildren E l; (c :: r.1, r.2) else ([], some c)

/-- `element_setstate_from_attributes`, `:1048-1133`. -/
def fromAttributes (E : Env O) (el : El O) (tag attrib text tail children : Option O) : El O × Py Unit :=
  match tag with
  | none => (el, .error (.typeError "tag may not be NULL"))
  | some t =>
    let el := { el with tag := t, text := joined E text, tail := joined E tail }
    if children.isNone && attrib.isNone then (el, .ok ())
    else match children with
      | some c =>
        match E.items c with
        | none => (el, .error (.typeError "'_children' is not a list"))
        | some l =>
          match copyChildren E l with
          | (done, some bad) =>
            ({ el with children := done }, .error (.typeError s!"expected an Element, not \"{String.ofList (cutUtf8 200 (E.typeName bad).toList)}\""))
          | (done, none) => ({ el with children := done, attrib := attrib }, .ok ())
      | none => ({ el with attrib := attrib }, .ok ())

/-- `element_setstate_from_Python`, `:1139-1163`. -/
def setstate (E : Env O) (el : El O) (d : List (Key × O)) : El O × Py Unit :=
  match parseState E d with
  | .error e => (el, .error e)
  | .ok vs => fromAttributes E el (vs.getD 0 none) (vs.getD 1 none) (vs.getD 2 none) (vs.getD 3 none) (vs.getD 4 none)

/-! ## The specification -/

abbrev Fn := {O : Type} → Env O → El O → List (Key × O) → El O × Py Unit

/-- What each dict does: `d` is any list of items with different keys. -/
def SetstateOf (f : Fn) : Prop :=
  ∀ (O : Type) (E : Env O) (el : El O) (d : List (Key × O)), (d.map (·.1)).Nodup →
    -- more items than names
    (5 < d.length → f E el d = (el, .error (.typeError s!"function takes at most 5 keyword arguments ({d.length} given)"))) ∧
    -- the first key that is none of the five decides
    (∀ (pre : List (Key × O)) (k : Key) (v : O) (post : List (Key × O)), d = pre ++ (k, v) :: post → d.length ≤ 5 → (∀ p ∈ pre, ∃ s ∈ kwlist, p.1 = .str s) →
      (k = .other → f E el d = (el, .error (.typeError "keywords must be strings"))) ∧
      (∀ s, k = .str s → s ∉ kwlist → f E el d = (el, .error (unexpected E s)))) ∧
    -- only the five names
    ((∀ p ∈ d, ∃ s ∈ kwlist, p.1 = .str s) →
      let get (n : String) := d.lookup (.str n)
      (get "tag" = none → f E el d = (el, .error (.typeError "tag may not be NULL"))) ∧
      ∀ t, get "tag" = some t → ∃ el' r, f E el d = (el', r) ∧ el'.tag = t ∧
        (∀ v, get "text" = some v → el'.text = (v, E.exactList v)) ∧ (get "text" = none → el'.text = (E.pyNone, false)) ∧
        (∀ v, get "tail" = some v → el'.tail = (v, E.exactList v)) ∧ (get "tail" = none → el'.tail = (E.pyNone, false)) ∧
        (get "_children" = none → r = .ok () ∧ el'.children = el.children ∧
          (get "attrib" = none → el'.attrib = el.attrib) ∧ ∀ a, get "attrib" = some a → el'.attrib = some a) ∧
        ∀ c, get "_children" = some c →
          (E.items c = none → r = .error (.typeError "'_children' is not a list") ∧ el'.children = el.children ∧ el'.attrib = el.attrib) ∧
          ∀ l, E.items c = some l →
            ((∀ x ∈ l, E.isElement x = true) → r = .ok () ∧ el'.children = l ∧ el'.attrib = get "attrib") ∧
            ∀ pre bad post, l = pre ++ bad :: post → (∀ x ∈ pre, E.isElement x = true) → E.isElement bad = false →
              r = .error (.typeError s!"expected an Element, not \"{String.ofList (cutUtf8 200 (E.typeName bad).toList)}\"") ∧
              el'.children = pre ∧ el'.attrib = el.attrib)

def SetstateExact : Prop := SetstateOf @setstate

/-! ## Proof -/

theorem known_iff (k : Key) : known k = true ↔ ∃ s ∈ kwlist, k = .str s := by
  cases k <;> simp [known]

theorem lookup_none_iff {d : List (Key × O)} {k : Key} : d.lookup k = none ↔ k ∉ d.map (·.1) := by
  induction d with
  | nil => simp
  | cons p d ih =>
    obtain ⟨a, v⟩ := p
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simpa using h
      simp only [List.lookup, this, List.map_cons, List.mem_cons, h, false_or]; exact ih

/-- How many of the names are keys. -/
def hits (ns : List String) (d : List (Key × O)) : Nat := (ns.filter fun n => (d.lookup (.str n)).isSome).length

theorem scan_eq (d : List (Key × O)) : ∀ (ns : List String) (nk : Nat), hits ns d ≤ nk →
    scan ns d nk = (ns.map fun n => d.lookup (.str n), nk - hits ns d)
  | [], nk, _ => by simp [scan, hits]
  | n :: ns, nk, h => by
    unfold scan
    by_cases h0 : nk = 0
    · rw [if_pos h0]; subst h0
      have h1 : (n :: ns).filter (fun n => (d.lookup (.str n)).isSome) = [] := List.length_eq_zero_iff.1 (by unfold hits at h; omega)
      rw [List.filter_eq_nil_iff] at h1
      have h2 : ∀ m ∈ n :: ns, d.lookup (.str m) = none := fun m hm => by
        have h2 := h1 m hm
        cases h3 : d.lookup (.str m) with
        | none => rfl
        | some v => rw [h3] at h2; exact absurd rfl h2
      simp only [Nat.zero_sub, Prod.mk.injEq, and_true]
      symm; rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact h2 m hm
    · rw [if_neg h0]
      cases hl : d.lookup (.str n) with
      | none =>
        have e : hits (n :: ns) d = hits ns d := by simp [hits, hl]
        rw [e] at h ⊢
        simp only [scan_eq d ns nk h, List.map_cons, hl]
      | some v =>
        have e : hits (n :: ns) d = hits ns d + 1 := by simp [hits, hl]
        rw [e] at h ⊢
        simp only [scan_eq d ns (nk - 1) (by omega), List.map_cons, hl, Prod.mk.injEq, true_and]; omega

/-- The names that are keys are as many as the keys that are names. -/
theorem hits_eq (d : List (Key × O)) (hd : (d.map (·.1)).Nodup) : hits kwlist d = (d.filter fun p => known p.1).length := by
  have a : ((kwlist.filter fun n => (d.lookup (.str n)).isSome).map Key.str).Perm ((d.map (·.1)).filter known) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro k
      simp only [List.mem_map, List.mem_filter, known_iff]
      constructor
      · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
        refine ⟨?_, n, h1, rfl⟩
        apply Classical.byContradiction; intro h
        rw [← List.mem_map, ← lookup_none_iff] at h; rw [h] at h2; cases h2
      · rintro ⟨h1, n, h2, rfl⟩
        refine ⟨n, ⟨h2, ?_⟩, rfl⟩
        cases h : d.lookup (.str n) with
        | some v => rfl
        | none => rw [lookup_none_iff] at h; exact absurd (List.mem_map.2 h1) h
    · exact ((List.Pairwise.filter _ (by decide : kwlist.Nodup)).map _ fun a b h e => h (by cases e; rfl))
    · exact List.Pairwise.filter _ hd
  have b := a.length_eq
  rw [List.length_map] at b
  unfold hits; rw [b, List.filter_map, List.length_map]; rfl

theorem parse_known (E : Env O) (d : List (Key × O)) (hd : (d.map (·.1)).Nodup) (h : ∀ p ∈ d, known p.1 = true) :
    parseState E d = .ok (kwlist.map fun n => d.lookup (.str n)) := by
  have e : hits kwlist d = d.length := by rw [hits_eq d hd, List.filter_eq_self.2 h]
  have l : d.length ≤ 5 := by rw [← e]; exact List.length_filter_le _ _
  unfold parseState
  rw [if_neg (by omega), scan_eq d _ _ (by omega), e]
  simp

theorem parse_unknown (E : Env O) (d : List (Key × O)) (hd : (d.map (·.1)).Nodup) (h5 : d.length ≤ 5) {pre post : List (Key × O)} {k : Key} {v : O}
    (e : d = pre ++ (k, v) :: post) (h : ∀ p ∈ pre, known p.1 = true) (hk : known k = false) :
    parseState E d = .error (match k with | .other => .typeError "keywords must be strings" | .str s => unexpected E s) := by
  have hlt : hits kwlist d < d.length := by
    rw [hits_eq d hd, e, List.filter_append, List.filter_cons]
    simp only [hk, Bool.false_eq_true, if_false, List.length_append, List.length_cons]
    have := List.length_filter_le (fun p : Key × O => known p.1) pre
    have := List.length_filter_le (fun p : Key × O => known p.1) post
    omega
  have hf : d.find? (fun p => !known p.1) = some (k, v) := by
    rw [e, List.find?_append, List.find?_eq_none.2 (by intro p hp; simp [h p hp])]
    simp [hk]
  unfold parseState
  rw [if_neg (by omega), scan_eq d _ _ (by omega)]
  simp only [hf]
  rw [if_pos (by omega)]
  cases k <;> rfl

theorem copy_all (E : Env O) : ∀ l : List O, (∀ x ∈ l, E.isElement x = true) → copyChildren E l = (l, none)
  | [], _ => rfl
  | c :: l, h => by
    unfold copyChildren
    rw [if_pos (h c (by simp)), copy_all E l fun x hx => h x (by simp [hx])]

theorem copy_bad (E : Env O) (bad : O) (post : List O) (hb : E.isElement bad = false) : ∀ l : List O, (∀ x ∈ l, E.isElement x = true) →
    copyChildren E (l ++ bad :: post) = (l, some bad)
  | [], _ => by simp [copyChildren, hb]
  | c :: l, h => by
    rw [List.cons_append]
    unfold copyChildren
    rw [if_pos (h c (by simp)), copy_bad E bad post hb l fun x hx => h x (by simp [hx])]

theorem setstateExact_proven : SetstateExact := by
  intro O E el d hd
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold setstate parseState
    rw [if_pos h]
  · intro pre k v post e h5 hp
    have hp' : ∀ p ∈ pre, known p.1 = true := fun p h => (known_iff _).2 (hp p h)
    constructor
    · rintro rfl
      unfold setstate
      rw [parse_unknown E d hd h5 e hp' rfl]
    · rintro s rfl hs
      unfold setstate
      rw [parse_unknown E d hd h5 e hp' (by simpa [known] using hs)]
  · intro h get
    have hs : setstate E el d = fromAttributes E el (get "tag") (get "attrib") (get "text") (get "tail") (get "_children") := by
      unfold setstate
      rw [parse_known E d hd fun p hp => (known_iff _).2 (h p hp)]
      rfl
    rw [hs]
    generalize get "tag" = tag, get "attrib" = attrib, get "text" = text, get "tail" = tail, get "_children" = children
    refine ⟨?_, ?_⟩
    · rintro rfl; rfl
    · rintro t rfl
      have j : ∀ x : Option O, (∀ v, x = some v → joined E x = (v, E.exactList v)) ∧ (x = none → joined E x = (E.pyNone, false)) :=
        fun x => ⟨by rintro v rfl; rfl, by rintro rfl; rfl⟩
      refine ⟨(fromAttributes E el (some t) attrib text tail children).1, (fromAttributes E el (some t) attrib text tail children).2, rfl, ?_⟩
      cases children with
      | none =>
        cases attrib with
        | none => simp [fromAttributes]; exact ⟨(j text).1, (j text).2, (j tail).1, (j tail).2⟩
        | some a => simp [fromAttributes]; exact ⟨(j text).1, (j text).2, (j tail).1, (j tail).2⟩
      | some c =>
        cases hc : E.items c with
        | none => simp [fromAttributes, hc]; exact ⟨(j text).1, (j text).2, (j tail).1, (j tail).2⟩
        | some l =>
          rcases hl : copyChildren E l with ⟨done, _ | bad⟩
          · simp only [fromAttributes, hc, hl, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false, true_and, reduceCtorEq,
              false_implies, implies_true, Option.some.injEq, forall_eq']
            refine ⟨(j text).1, (j text).2, (j tail).1, (j tail).2, fun hx => ?_, ?_⟩
            · rw [copy_all E l hx] at hl; cases hl; exact ⟨rfl, trivial⟩
            · rintro pre bad post rfl h1 h2
              rw [copy_bad E bad post h2 pre h1] at hl; cases hl
          · simp only [fromAttributes, hc, hl, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false, true_and, reduceCtorEq,
              false_implies, implies_true, Option.some.injEq, forall_eq']
            refine ⟨(j text).1, (j text).2, (j tail).1, (j tail).2, fun hx => ?_, ?_⟩
            · rw [copy_all E l hx] at hl; cases hl
            · rintro pre bad' post rfl h1 h2
              rw [copy_bad E bad' post h2 pre h1] at hl; cases hl; exact ⟨rfl, rfl, trivial⟩

/-! ## Wrong functions -/

namespace Wrong

/-- Numbers: 0 is None, 1 the list `[5]`, 2 the list `[5, 9]`, 5 an Element. -/
def E : Env Nat where
  pyNone := 0
  exactList n := n = 1 || n = 2
  items n := if n = 1 then some [5] else if n = 2 then some [5, 9] else none
  isElement n := n = 5
  typeName _ := "int"
  suggest _ := none

def el : El Nat := ⟨7, (0, false), (0, false), some 3, [5, 5]⟩

/-- The attrib alone. -/
def attribOnly : Fn := fun {O} _ el d => match d.lookup (.str "attrib") with
  | some a => ({ el with attrib := some a }, .ok ())
  | none => (el, .ok ())
/-- `setstate`, but an unknown key is not looked at. -/
def anyKey : Fn := fun {O} E el d => setstate E el (d.filter fun p => known p.1)
/-- With children and no attrib, the old attrib stays. -/
def keepAttrib : Fn := fun {O} E el d => let r := setstate E el d
  match d.lookup (.str "attrib") with
  | none => ({ r.1 with attrib := el.attrib }, r.2)
  | some _ => r
/-- A bad child leaves the children as they were. -/
def rollback : Fn := fun {O} E el d => let r := setstate E el d
  match r.2 with
  | .error _ => ({ r.1 with children := el.children }, r.2)
  | .ok _ => r
/-- The tag is stored last, when all is well. -/
def tagLast : Fn := fun {O} E el d => let r := setstate E el d
  match r.2 with
  | .error _ => ({ r.1 with tag := el.tag }, r.2)
  | .ok _ => r

theorem step (f : Fn) (h : SetstateOf f) (d : List (Key × Nat)) (hd : (d.map (·.1)).Nodup) (hk : ∀ p ∈ d, known p.1 = true) (t : Nat)
    (ht : d.lookup (.str "tag") = some t) : (f E el d).1.tag = t := by
  obtain ⟨e, r, h1, h2, _⟩ := ((h Nat E el d hd).2.2 fun p hp => (known_iff _).1 (hk p hp)).2 t ht
  exact (congrArg (·.1.tag) h1).trans h2

theorem attribOnly_wrong : ¬ SetstateOf @attribOnly := fun h =>
  absurd (step _ h [(.str "tag", 8), (.str "attrib", 4)] (by decide) (by decide) 8 rfl) (by decide)

theorem tagLast_wrong : ¬ SetstateOf @tagLast := fun h =>
  absurd (step _ h [(.str "tag", 8), (.str "_children", 4)] (by decide) (by decide) 8 rfl) (by decide)

theorem anyKey_wrong : ¬ SetstateOf @anyKey := by
  intro h
  have := ((h Nat E el [(.str "tag", 8), (.str "x", 1)] (by decide)).2.1 [(.str "tag", 8)] (.str "x") 1 [] rfl (by decide)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨"tag", by decide, rfl⟩)).2 "x" rfl (by decide)
  have := congrArg (·.1.tag) this
  exact absurd this (by decide)

theorem keepAttrib_wrong : ¬ SetstateOf @keepAttrib := by
  intro h
  obtain ⟨e, r, h1, _, _, _, _, _, _, h2⟩ := ((h Nat E el [(.str "tag", 8), (.str "_children", 1)] (by decide)).2.2
    (fun p hp => (known_iff _).1 ((by decide : ∀ p ∈ [(Key.str "tag", 8), (Key.str "_children", 1)], known p.1 = true) p hp))).2 8 rfl
  have h3 := (((h2 1 rfl).2 [5] rfl).1 (by decide)).2.2
  have := congrArg (·.1.attrib) h1
  simp only at this
  rw [h3] at this
  exact absurd this (by decide)

theorem rollback_wrong : ¬ SetstateOf @rollback := by
  intro h
  obtain ⟨e, r, h1, _, _, _, _, _, _, h2⟩ := ((h Nat E el [(.str "tag", 8), (.str "_children", 2)] (by decide)).2.2
    (fun p hp => (known_iff _).1 ((by decide : ∀ p ∈ [(Key.str "tag", 8), (Key.str "_children", 2)], known p.1 = true) p hp))).2 8 rfl
  have h3 := (((h2 2 rfl).2 [5, 9] rfl).2 [5] 9 [] rfl (by decide) (by decide)).2.1
  have := congrArg (·.1.children) h1
  simp only at this
  rw [h3] at this
  exact absurd this (by decide)

end Wrong

end PyLean.TextLibs.Setstate
