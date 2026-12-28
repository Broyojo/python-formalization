import PyLean.TextLibs.Dom.ExpatDoc

/-! `ElementInfo` as the DOM asks it, the errors of `_parse_ns_name`, and `FragmentBuilder._getDeclarations` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- An `ElementInfo` with its tag name -/
structure EI where
  info : Info
  tag : T
  deriving DecidableEq, Repr
/-- The name of a TypeInfo: `minidom._no_type` has None. The namespace is None in all of them. -/
abbrev Ty := Option T
def keyError (k : T) : E := ⟨"KeyError", [.s k]⟩
/-- `_typeinfo_map` (:48-58) -/
def typeMap (t : T) : Option T :=
  if t = cs "CDATA" then some (cs "cdata") else if t = cs "ENUM" then some (cs "enumeration") else if t = cs "ENTITY" then some (cs "entity")
  else if t = cs "ENTITIES" then some (cs "entities") else if t = cs "ID" then some (cs "id") else if t = cs "IDREF" then some (cs "idref")
  else if t = cs "IDREFS" then some (cs "idrefs") else if t = cs "NMTOKEN" then some (cs "nmtoken") else if t = cs "NMTOKENS" then some (cs "nmtokens") else none
def typeOf (t : T) : Except E Ty := match t with
  | [] => .error (err "IndexError" "string index out of range")
  | c :: r => if c = 40 then .ok (some (cs "enumeration")) else match typeMap (c :: r) with | some n => .ok (some n) | none => .error (keyError (c :: r))
/-- `getAttributeType` (:75-83): the loop over `_attr_info` -/
def attrType (a : T) : List (T × T × Option T × Bool) → Except E Ty
  | [] => .ok none
  | (n, t, _, _) :: r => if n = a then typeOf t else attrType a r
def EI.getAttributeType (i : EI) (a : T) : Except E Ty := attrType a i.info.attrs
/-- `getAttributeTypeNS` (:85-86) -/
def EI.getAttributeTypeNS (_ : EI) (_ : Option T) (_ : T) : Ty := none
/-- `isElementContent` (:88-94) and `isEmpty` (:96-100): `_model` is a tuple that is not empty, or None. -/
def EI.isElementContent (i : EI) : Bool := i.info.elContent
def EI.isEmpty (i : EI) : Bool := match i.info.model with | some t => t == 1 | none => false
/-- The argument of `isId`: a text, or the pair that `isIdNS` makes -/
inductive Arg2 | name (a : T) | pair (u : Option T) (l : T)
/-- `info[1] == aname`; a pair is never equal to a text. -/
def Arg2.is (n : T) : Arg2 → Bool | .name a => n == a | .pair _ _ => false
/-- `isId` (:102-106) -/
def isIdIn (a : Arg2) : List (T × T × Option T × Bool) → Bool
  | [] => false
  | (n, t, _, _) :: r => if a.is n = true then t == cs "ID" else isIdIn a r
def EI.isId (i : EI) (a : Arg2) : Bool := isIdIn a i.info.attrs
/-- `isIdNS` (:108-110) -/
def EI.isIdNS (i : EI) (_ : Option T) (_ : T) (auri : Option T) (aname : T) : Bool := i.isId (.pair auri aname)
/-- `__init__` (:64-67), `__getstate__` (:69-70) and `__setstate__` (:72-73) -/
def EI.init (tag : T) (model : Option Nat) : EI := ⟨{ attrs := [], model := model }, tag⟩
def EI.getstate (i : EI) : List (T × T × Option T × Bool) × Option Nat × T := (i.info.attrs, i.info.model, i.tag)
def EI.setstate (_ : EI) (s : List (T × T × Option T × Bool) × Option Nat × T) : EI := ⟨{ attrs := s.1, model := s.2.1 }, s.2.2⟩

/-! ### What the DTD says of an attribute -/
/-- The type of the first declaration for a counts (XML 1.0, 3.3); `none`: no declaration. -/
inductive Declared (a : T) (l : List (T × T × Option T × Bool)) : Option T → Prop
  | first (x y) (t d r) : l = x ++ (a, t, d, r) :: y → (∀ p ∈ x, p.1 ≠ a) → Declared a l (some t)
  | none : (∀ p ∈ l, p.1 ≠ a) → Declared a l none
/-- The types that are a word of their own, with the names that the DOM gives them -/
def words : List (T × T) := [(cs "CDATA", cs "cdata"), (cs "ENTITY", cs "entity"), (cs "ENTITIES", cs "entities"), (cs "ID", cs "id"), (cs "IDREF", cs "idref"), (cs "IDREFS", cs "idrefs"), (cs "NMTOKEN", cs "nmtoken"), (cs "NMTOKENS", cs "nmtokens")]
/-- `getAttributeType`, `isId` and `isIdNS` for a declared type as expat reports it: a word, an enumeration `(a|b)`, or `NOTATION(n)`. A notation type is not in the table, and that is a KeyError. `isIdNS` compares a pair with texts, so its answer is always no. -/
def AttrTypeLaw (gt : EI → T → Except E Ty) (gtNS : EI → Option T → T → Ty) (id_ : EI → Arg2 → Bool) (idNS : EI → Option T → T → Option T → T → Bool) : Prop := ∀ (i : EI) (a : T),
  (∃ t, Declared a i.info.attrs t) ∧ ∀ t, Declared a i.info.attrs t →
    (t = none → gt i a = .ok none ∧ id_ i (.name a) = false) ∧
    (∀ w, t = some w → (id_ i (.name a) = true ↔ w = cs "ID") ∧
      (∀ n, (w, n) ∈ words → gt i a = .ok (some n)) ∧
      (∀ b, w = 40 :: b → gt i a = .ok (some (cs "enumeration"))) ∧
      (∀ b, w = cs "NOTATION" ++ b → gt i a = .error ⟨"KeyError", [.s w]⟩)) ∧
    (∀ eu en u, gtNS i u a = none ∧ idNS i eu en u a = false)
theorem declared_total (a : T) : ∀ l, ∃ t, Declared a l t
  | [] => ⟨_, .none fun _ h => by cases h⟩
  | (n, t, d, r) :: l => by
    by_cases h : n = a
    · subst h; exact ⟨_, .first [] l t d r rfl fun _ h => by cases h⟩
    · obtain ⟨t', h'⟩ := declared_total a l
      cases h' with
      | first x y t2 d2 r2 e q => exact ⟨_, .first ((n, t, d, r) :: x) y t2 d2 r2 (by rw [e]; rfl) fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact h; exact q p hp⟩
      | none q => exact ⟨_, .none fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact h; exact q p hp⟩
theorem attrType_first (a t : T) (d : Option T) (r : Bool) (y) : ∀ x : List (T × T × Option T × Bool), (∀ p ∈ x, p.1 ≠ a) → attrType a (x ++ (a, t, d, r) :: y) = typeOf t ∧ isIdIn (.name a) (x ++ (a, t, d, r) :: y) = (t == cs "ID")
  | [], _ => by simp [attrType, isIdIn, Arg2.is]
  | (n, t', d', r') :: x, h => by
    have h1 : n ≠ a := h _ (.head _)
    have := attrType_first a t d r y x fun p hp => h p (.tail _ hp)
    simp only [List.cons_append, attrType, isIdIn, if_neg h1, Arg2.is, beq_iff_eq]; exact this
theorem attrType_none (a : T) : ∀ x : List (T × T × Option T × Bool), (∀ p ∈ x, p.1 ≠ a) → attrType a x = .ok none ∧ isIdIn (.name a) x = false
  | [], _ => ⟨rfl, rfl⟩
  | (n, t', d', r') :: x, h => by
    have h1 : n ≠ a := h _ (.head _)
    simp only [attrType, isIdIn, if_neg h1, Arg2.is, beq_iff_eq]; exact attrType_none a x fun p hp => h p (.tail _ hp)
theorem isId_pair (u : Option T) (l : T) : ∀ x, isIdIn (.pair u l) x = false
  | [] => rfl
  | (n, t, d, r) :: x => by simp [isIdIn, Arg2.is, isId_pair u l x]
theorem notation_not (b : T) : typeMap (cs "NOTATION" ++ b) = none := by
  have h : cs "NOTATION" = [78, 79, 84, 65, 84, 73, 79, 78] := by decide
  rw [h]; unfold typeMap
  have e : ∀ w : T, w.take 3 ≠ [78, 79, 84] → ¬ ([78, 79, 84, 65, 84, 73, 79, 78] ++ b = w) := fun w hw e => hw (by rw [← e]; rfl)
  rw [if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide)), if_neg (e _ (by decide))]
theorem typeOf_word {w : T} {n : T} (h0 : w.head? ≠ none ∧ w.head? ≠ some 40) (h : typeMap w = some n) : typeOf w = .ok (some n) := by
  cases w with
  | nil => exact absurd rfl h0.1
  | cons c r => unfold typeOf; dsimp only; rw [if_neg (fun e => h0.2 (by rw [e]; rfl)), h]
theorem typeOf_notation (b : T) : typeOf (cs "NOTATION" ++ b) = .error (keyError (cs "NOTATION" ++ b)) := by
  have h := notation_not b
  rw [show cs "NOTATION" ++ b = 78 :: (cs "OTATION" ++ b) by rw [show cs "NOTATION" = 78 :: cs "OTATION" by decide]; rfl] at h ⊢
  unfold typeOf; dsimp only; rw [if_neg (by decide), h]
theorem attrTypeLaw_proven : AttrTypeLaw EI.getAttributeType EI.getAttributeTypeNS EI.isId EI.isIdNS := by
  intro i a
  refine ⟨declared_total a _, fun t D => ⟨fun h => ?_, fun w h => ?_, fun _ _ u => ⟨rfl, isId_pair u a _⟩⟩⟩
  · subst h; cases D with | none q => exact attrType_none a _ q
  · subst h
    cases D with
    | first x y _ d r e q =>
      have F := attrType_first a w d r y x q
      unfold EI.getAttributeType EI.isId; rw [e, F.1, F.2]
      refine ⟨by simp, fun n hn => ?_, fun b hb => ?_, fun b hb => ?_⟩
      · simp only [words, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact typeOf_word (by decide) (by decide)
      · subst hb; rfl
      · subst hb
        exact typeOf_notation b
/-- The table of the DOM says that every declared attribute has a type. That is not so: `<!ATTLIST a x NOTATION (n) #IMPLIED>`. -/
def TypeKnown (gt : EI → T → Except E Ty) : Prop := ∀ (i : EI) (a : T), ∃ t, gt i a = .ok t
theorem typeKnown_refuted : ¬TypeKnown EI.getAttributeType := fun h => by
  obtain ⟨t, h⟩ := h ⟨{ attrs := [(cs "x", cs "NOTATION(n)", none, false)] }, cs "a"⟩ (cs "x")
  rw [show EI.getAttributeType ⟨{ attrs := [(cs "x", cs "NOTATION(n)", none, false)] }, cs "a"⟩ (cs "x") = typeOf (cs "NOTATION" ++ cs "(n)") by simp only [EI.getAttributeType, attrType, if_true]; rw [show cs "NOTATION(n)" = cs "NOTATION" ++ cs "(n)" by decide], typeOf_notation] at h
  cases h
/-- The content models by their type in expat: EMPTY 1, ANY 2, MIXED 3, and name, choice and sequence 4, 5, 6. Element content: 4 to 6, and also EMPTY. Without a declaration neither. The state goes to an object and back, whatever that object was. -/
def InfoLaw (el em : EI → Bool) (mk : T → Option Nat → EI) (get : EI → List (T × T × Option T × Bool) × Option Nat × T) (set : EI → List (T × T × Option T × Bool) × Option Nat × T → EI) : Prop :=
  (∀ i, (el i = true ↔ ∃ t, i.info.model = some t ∧ t ≠ 2 ∧ t ≠ 3) ∧ (em i = true ↔ i.info.model = some 1)) ∧
  (∀ tag m, (mk tag m).tag = tag ∧ (mk tag m).info.model = m ∧ (mk tag m).info.attrs = []) ∧
  (∀ i j, set j (get i) = i) ∧ (∀ i, get i = (i.info.attrs, i.info.model, i.tag))
theorem infoLaw_proven : InfoLaw EI.isElementContent EI.isEmpty EI.init EI.getstate EI.setstate := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
  · unfold EI.isElementContent Info.elContent
    cases i.info.model <;> simp
  · unfold EI.isEmpty
    cases i.info.model <;> simp

/-! ### `_parse_ns_name` -/
/-- The parts with one space between them -/
def spaced : List T → T
  | [] => []
  | [a] => a
  | a :: r => a ++ 32 :: spaced r
/-- A name of two or three parts gives the URI, the local name, the prefix and the name as it was written; four parts and more, of which the first come from a URI with spaces, a ValueError. -/
def NsNameLaw (p : T → Except E (T × T × Option T × T)) : Prop := ∀ (l : List T), (∀ a ∈ l, 32 ∉ a) → 2 ≤ l.length →
  (∀ u n, l = [u, n] → p (spaced l) = .ok (u, n, none, n)) ∧ (∀ u n q, l = [u, n, q] → p (spaced l) = .ok (u, n, some q, q ++ 58 :: n)) ∧
  (4 ≤ l.length → p (spaced l) = .error ⟨"ValueError", [.s (cs "Unsupported syntax: spaces in URIs not supported: " ++ UnicodeObj.unicodeRepr (spaced l))]⟩)
theorem split_spaced : ∀ (l : List T), l ≠ [] → (∀ a ∈ l, 32 ∉ a) → splitSp (spaced l) = l
  | [], h, _ => absurd rfl h
  | [a], _, h => split_none a (h a (.head _))
  | a :: b :: r, _, h => by
    show splitSp (a ++ 32 :: spaced (b :: r)) = _
    rw [split_cons _ _ (h a (.head _)), split_spaced (b :: r) (by simp) fun x hx => h x (.tail _ hx)]
theorem nsNameLaw_proven : NsNameLaw nsName := by
  intro l h h2
  have S := split_spaced l (by intro e; subst e; simp at h2) h
  refine ⟨fun u n e => ?_, fun u n q e => ?_, fun h4 => ?_⟩
  · unfold nsName; rw [S, e]
  · unfold nsName; rw [S, e]; simp [show cs ":" = [58] by decide]
  · unfold nsName; rw [S]
    match l, h4 with
    | a :: b :: c :: d :: r, _ => rfl

/-! ### `_getDeclarations` (:648-682) -/
/-- `if s: s = s + "\n  "` -/
def gap (s : T) : T := if s = [] then s else s ++ cs "\n  "
def orNone (o : Option T) : T := o.getD (cs "None")
def truthy (o : Option T) : Bool := match o with | some (_ :: _) => true | _ => false
def notaLoop : List Decl → T → T
  | [], s => s
  | d :: r, s =>
    let s := gap s ++ cs "<!NOTATION " ++ d.name
    notaLoop r (if truthy d.pub = true then s ++ cs " PUBLIC \"" ++ orNone d.pub ++ cs "\"\n             \"" ++ orNone d.sys ++ cs "\">" else s ++ cs " SYSTEM \"" ++ orNone d.sys ++ cs "\">")
def entLoop : List Decl → T → Except E T
  | [], s => .ok s
  | d :: r, s =>
    let s := gap s ++ cs "<!ENTITY " ++ d.name
    match (if truthy d.pub = true then .ok (s ++ cs " PUBLIC \"" ++ orNone d.pub ++ cs "\"\n             \"" ++ orNone d.sys ++ cs "\"")
      else if truthy d.sys = true then .ok (s ++ cs " SYSTEM \"" ++ orNone d.sys ++ cs "\"")
      else match d.value with | none => .error (noneHas "data") | some v => .ok (s ++ cs " \"" ++ v ++ cs "\"") : Except E T) with
    | .error e => .error e
    | .ok s => entLoop r ((if truthy d.nota = true then s ++ cs " NOTATION " ++ orNone d.nota else s) ++ cs ">")
/-- The context: the Document itself, whose ownerDocument is None, or a node of a document with or without a doctype -/
inductive Ctx | document | node (dt : Option (List Decl × List Decl))
def getDeclarations : Ctx → Except E T
  | .document => .error (noneHas "doctype")
  | .node none => .ok []
  | .node (some (ents, nots)) => entLoop ents (notaLoop nots [])

/-- The two lists go together, one by one. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {a b l m} : R a b → Each R l m → Each R (a :: l) (b :: m)
/-- One declaration as text. A notation: with its public identifier and the system identifier behind it (`None` when it has none), or with the system identifier alone. -/
inductive NotaText (d : Decl) : T → Prop
  | pub (p : T) : d.pub = some p → p ≠ [] → NotaText d (cs "<!NOTATION " ++ d.name ++ cs " PUBLIC \"" ++ p ++ cs "\"\n             \"" ++ orNone d.sys ++ cs "\">")
  | sys : d.pub = none ∨ d.pub = some [] → NotaText d (cs "<!NOTATION " ++ d.name ++ cs " SYSTEM \"" ++ orNone d.sys ++ cs "\">")
/-- An entity: by its identifiers, or, when it has none, by its value; NOTATION and a name behind it when it is unparsed -/
def ndata (d : Decl) (n : T) : Prop := (d.nota = none ∨ d.nota = some []) ∧ n = [] ∨ ∃ m, d.nota = some m ∧ m ≠ [] ∧ n = cs " NOTATION " ++ m
inductive EntText (d : Decl) : T → Prop
  | pub (p n : T) : d.pub = some p → p ≠ [] → ndata d n → EntText d (cs "<!ENTITY " ++ d.name ++ cs " PUBLIC \"" ++ p ++ cs "\"\n             \"" ++ orNone d.sys ++ cs "\"" ++ n ++ cs ">")
  | sys (y n : T) : d.pub = none ∨ d.pub = some [] → d.sys = some y → y ≠ [] → ndata d n → EntText d (cs "<!ENTITY " ++ d.name ++ cs " SYSTEM \"" ++ y ++ cs "\"" ++ n ++ cs ">")
  | value (v n : T) : d.pub = none ∨ d.pub = some [] → d.sys = none ∨ d.sys = some [] → d.value = some v → ndata d n → EntText d (cs "<!ENTITY " ++ d.name ++ cs " \"" ++ v ++ cs "\"" ++ n ++ cs ">")
/-- An entity that has neither an identifier nor a value (the document type is not from a parser then) -/
def Bare1 (d : Decl) : Prop := (d.pub = none ∨ d.pub = some []) ∧ (d.sys = none ∨ d.sys = some []) ∧ d.value = none
/-- The texts one under the other -/
def lines : List T → T
  | [] => []
  | [a] => a
  | a :: r => a ++ cs "\n  " ++ lines r
/-- First the notations, then the entities, each in order, one under the other. The Document as context: AttributeError; so is an entity without anything. -/
def DeclTextLaw (p : Ctx → Except E T) : Prop :=
  p .document = .error ⟨"AttributeError", [.s (cs "'NoneType' object has no attribute 'doctype'")]⟩ ∧ p (.node none) = .ok [] ∧
  ∀ ents nots : List Decl, (∃ d ∈ ents, Bare1 d) ∧ p (.node (some (ents, nots))) = .error ⟨"AttributeError", [.s (cs "'NoneType' object has no attribute 'data'")]⟩ ∨
    ∃ a b, Each NotaText nots a ∧ Each EntText ents b ∧ p (.node (some (ents, nots))) = .ok (lines (a ++ b))
theorem truthy_iff (o : Option T) : (∃ p, o = some p ∧ p ≠ [] ∧ truthy o = true ∧ orNone o = p) ∨ ((o = none ∨ o = some []) ∧ truthy o = false) := by
  cases o with
  | none => exact .inr ⟨.inl rfl, rfl⟩
  | some p => cases p with
    | nil => exact .inr ⟨.inr rfl, rfl⟩
    | cons c r => exact .inl ⟨_, rfl, by simp, rfl, rfl⟩
theorem lines_snoc : ∀ (l : List T) (x : T), (∀ a ∈ l, a ≠ []) → gap (lines l) ++ x = lines (l ++ [x])
  | [], x, _ => by simp [gap, lines]
  | [a], x, h => by have := h a (.head _); simp [gap, lines, this]
  | a :: b :: r, x, h => by
    have h1 : a ≠ [] := h a (.head _)
    have ih := lines_snoc (b :: r) x fun y hy => h y (.tail _ hy)
    have h2 : lines (b :: r) ≠ [] := by
      have := h b (.tail _ (.head _))
      cases r with
      | nil => exact this
      | cons c r => simp [lines, this]
    have e1 : lines (a :: b :: r) = a ++ cs "\n  " ++ lines (b :: r) := rfl
    have e2 : lines (a :: b :: r ++ [x]) = a ++ cs "\n  " ++ lines (b :: r ++ [x]) := rfl
    rw [e1, e2, ← ih]
    unfold gap; rw [if_neg (by simp [h1]), if_neg h2]; simp
theorem nota_ok : ∀ (l : List Decl) (done : List T), (∀ a ∈ done, a ≠ []) → ∃ a, Each NotaText l a ∧ (∀ x ∈ a, x ≠ []) ∧ notaLoop l (lines done) = lines (done ++ a)
  | [], done, _ => ⟨[], .nil, (fun _ h => by cases h), by simp [notaLoop]⟩
  | d :: r, done, h => by
    have key : ∀ x, NotaText d x → x ≠ [] := fun x hx => by cases hx <;> simp [show cs "<!NOTATION " = 60 :: cs "!NOTATION " by decide]
    have go : ∀ x, NotaText d x → notaLoop (d :: r) (lines done) = notaLoop r (gap (lines done) ++ x) → ∃ a, Each NotaText (d :: r) a ∧ (∀ x ∈ a, x ≠ []) ∧ notaLoop (d :: r) (lines done) = lines (done ++ a) := fun x hx e => by
      rw [lines_snoc _ _ h] at e
      obtain ⟨a, a1, a2, a3⟩ := nota_ok r (done ++ [x]) fun y hy => by rcases List.mem_append.1 hy with hy | hy; exact h y hy; rw [List.mem_singleton.1 hy]; exact key x hx
      exact ⟨x :: a, .cons hx a1, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact key _ hx; exact a2 y hy, by rw [e, a3]; simp⟩
    rcases truthy_iff d.pub with ⟨p, h1, h2, h3, h4⟩ | ⟨h1, h3⟩
    · exact go _ (.pub p h1 h2) (by conv => lhs; unfold notaLoop
                                    simp only [h3, h4, if_true, List.append_assoc])
    · exact go _ (.sys h1) (by conv => lhs; unfold notaLoop
                               simp only [h3, Bool.false_eq_true, if_false, List.append_assoc])
theorem ent_ok : ∀ (l : List Decl) (done : List T), (∀ a ∈ done, a ≠ []) → (∃ d ∈ l, Bare1 d) ∧ entLoop l (lines done) = .error (noneHas "data") ∨ ∃ a, Each EntText l a ∧ entLoop l (lines done) = .ok (lines (done ++ a))
  | [], done, _ => .inr ⟨[], .nil, by simp [entLoop]⟩
  | d :: r, done, h => by
    have key : ∀ x, EntText d x → x ≠ [] := fun x hx => by cases hx <;> simp [show cs "<!ENTITY " = 60 :: cs "!ENTITY " by decide]
    have go : ∀ x, EntText d x → entLoop (d :: r) (lines done) = entLoop r (gap (lines done) ++ x) → (∃ x ∈ d :: r, Bare1 x) ∧ entLoop (d :: r) (lines done) = .error (noneHas "data") ∨ ∃ a, Each EntText (d :: r) a ∧ entLoop (d :: r) (lines done) = .ok (lines (done ++ a)) := fun x hx e => by
      rw [lines_snoc _ _ h] at e
      rcases ent_ok r (done ++ [x]) fun y hy => by rcases List.mem_append.1 hy with hy | hy; exact h y hy; rw [List.mem_singleton.1 hy]; exact key x hx with ⟨⟨d', a1, a2⟩, a3⟩ | ⟨a, a1, a3⟩
      · exact .inl ⟨⟨d', .tail _ a1, a2⟩, e.trans a3⟩
      · exact .inr ⟨x :: a, .cons hx a1, by rw [e, a3]; simp⟩
    obtain ⟨n, n1, n2⟩ : ∃ n, ndata d n ∧ ∀ s, (if truthy d.nota = true then s ++ cs " NOTATION " ++ orNone d.nota else s) = s ++ n := by
      rcases truthy_iff d.nota with ⟨m, h1, h2, h3, h4⟩ | ⟨h1, h3⟩
      · exact ⟨_, .inr ⟨m, h1, h2, rfl⟩, fun s => by rw [if_pos h3, h4]; simp⟩
      · exact ⟨[], .inl ⟨h1, rfl⟩, fun s => by rw [if_neg (by simp [h3])]; simp⟩
    rcases truthy_iff d.pub with ⟨p, h1, h2, h3, h4⟩ | ⟨h1, h3⟩
    · have hx : EntText d _ := .pub p n h1 h2 n1
      refine go _ hx ?_
      show (match (if truthy d.pub = true then _ else _ : Except E T) with | .error e => _ | .ok s => _) = _
      rw [if_pos h3]
      show entLoop r ((if truthy d.nota = true then _ else _) ++ cs ">") = _
      rw [n2, h4]
      congr 1
      simp only [List.append_assoc]
    · rcases truthy_iff d.sys with ⟨y, g1, g2, g3, g4⟩ | ⟨g1, g3⟩
      · exact go _ (.sys y n h1 g1 g2 n1) (by conv => lhs; unfold entLoop
                                              simp only [h3, g3, g4, Bool.false_eq_true, if_false, if_true, n2]; simp only [List.append_assoc])
      · cases hv : d.value with
        | none => exact .inl ⟨⟨d, .head _, h1, g1, hv⟩, by unfold entLoop; simp only [h3, g3, hv, Bool.false_eq_true, if_false]⟩
        | some v => exact go _ (.value v n h1 g1 hv n1) (by conv => lhs; unfold entLoop
                                                            simp only [h3, g3, hv, Bool.false_eq_true, if_false, n2]; simp only [List.append_assoc])
theorem declTextLaw_proven : DeclTextLaw getDeclarations := by
  refine ⟨rfl, rfl, fun ents nots => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := nota_ok nots [] fun _ h => by cases h
  have a3 : notaLoop nots [] = lines a := a3
  show _ ∧ entLoop ents (notaLoop nots []) = _ ∨ _
  rw [a3]
  rcases ent_ok ents a a2 with h | ⟨b, b1, b2⟩
  · exact .inl h
  · exact .inr ⟨a, b, a1, b1, by show entLoop ents (notaLoop nots []) = _; rw [a3]; exact b2⟩
end PyLean.TextLibs.Dom.Xb
