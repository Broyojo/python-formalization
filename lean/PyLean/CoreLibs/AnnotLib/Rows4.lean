import PyLean.CoreLibs.AnnotLib.Rows3

/-! What the registry names for Lib/annotationlib.py, fourth part: the other methods of `_Stringifier`, and `_StringifierDict`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable (E : Env)

/-! ### The small methods of `_Stringifier` -/

/-- `_Stringifier(node, globals, owner, is_class, cell, stringifier_dict=, extra_names=)`: an AssertionError without text if the node is no tree and no str. Or else each of the twelve slots: the arguments as they are, False for `__forward_is_argument__`, and None for `__arg__`, `__forward_module__`, `__code__` and `__resolved_str_cache__`. -/
def InitSIs (n : New) (r : R Fr) : Prop := (n.node = .none → r = .error ("AssertionError", [])) ∧ (n.node ≠ .none → ∃ f, r = .ok f ∧ f.isRef = false ∧ f.arg = none ∧ f.isArg = .k (.bool false) ∧ f.isClass = n.isClass ∧ f.module = .k .none ∧
  f.code = none ∧ f.node = n.node ∧ f.globals = n.globals ∧ f.extra = n.extra ∧ f.cell = n.cell ∧ f.owner = n.owner ∧ f.sd = n.sd ∧ f.cache = none)
theorem initSE : OnlyP InitSIs initS := fun n r => by
  unfold InitSIs initS
  by_cases h : n.node = .none
  · rw [if_pos h]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun h' => absurd h h'⟩⟩
  · rw [if_neg h]; constructor
    · intro k; obtain ⟨f, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := k.2 h
      obtain ⟨⟩ := f; dsimp only at *; subst_vars; rfl
    · rintro rfl; exact ⟨fun h' => absurd h' h, fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
/-- `__get_ast`: a Name for a single name, and else the tree itself. -/
def TreeIs (f : Fr) (r : A) : Prop := (∀ s, f.node = .name s → r = .node "Name" [.id s, .node "Load" []]) ∧ (∀ a, f.node = .ast a → r = a) ∧ (f.node = .none → r = .nul)
theorem treeE : OnlyP TreeIs treeOf := fun f r => by unfold TreeIs treeOf; cases f.node <;> simp
/-- `repr`: a single name as it is, and else the text of `ast.unparse` for the tree, or its exception. Nothing changes. -/
def ReprSIs (i : Nat × St) (r : R PStr) : Prop := (∀ s, (i.2.fr i.1).node = .name s → r = .ok s) ∧ (∀ a, (i.2.fr i.1).node = .ast a → r = E.unparse i.2 a) ∧ ((i.2.fr i.1).node = .none → r = E.unparse i.2 .nul)
theorem reprSE : OnlyP (ReprSIs E) (fun i => reprS E i.1 i.2) := fun i r => by unfold ReprSIs reprS; cases h : (i.2.fr i.1).node <;> simp [h]
/-- `format(self, spec)`: always this TypeError, for every object and format; nothing changes. -/
def FormatIs (i : Nat × PStr × St) (r : R PStr × St) : Prop := r = (.error ("TypeError", cs "Cannot stringify annotation containing string formatting"), i.2.2)
theorem formatE : OnlyP FormatIs (fun i => format i.1 i.2.1 i.2.2) := fun _ _ => Iff.rfl
/-- `hash(self)`: the identity of the object, whatever its slots are; so two objects have two hashes, also with one tree. Nothing changes. -/
def HashIs (f : Nat → St → R Nat × St) : Prop := (∀ i s, f i s = (.ok i, s)) ∧ ∀ i j s, (f i s).1 = (f j s).1 → i = j
theorem hashE (f) : HashIs f ↔ f = hashS := ⟨fun h => funext fun i => funext fun s => h.1 i s, fun h => by subst h; exact ⟨fun _ _ => rfl, fun i j s h => by cases h; rfl⟩⟩

/-! ### `_StringifierDict` -/

/-- The arguments of `_StringifierDict(namespace, globals=, owner=, is_class=, format=)`. -/
abbrev DictIn := Names × Option Nat × Option Nat × V × Nat
/-- The items are those of the namespace, which is kept too; the arguments are kept; `stringifiers` is empty and `next_id` is 1. -/
def InitDIs (i : DictIn) (r : SD) : Prop := r.items = i.1 ∧ r.ns = i.1 ∧ r.globals = i.2.1 ∧ r.owner = i.2.2.1 ∧ r.isClass = i.2.2.2.1 ∧ r.format = i.2.2.2.2 ∧ r.made = [] ∧ r.nextId = 1
theorem initDE : OnlyP InitDIs (fun i => initD i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := fun i r => by
  unfold InitDIs initD; obtain ⟨a, b, c, d, e⟩ := i; obtain ⟨⟩ := r; dsimp only; constructor
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- `d[key]` for a name that is not there: a new stringifier for this single name, with `globals`, `owner` and `is_class` of the dict, which it also refers to, and without other names or a cell. It is appended to `stringifiers`; the items of the dict stay as they are, so the next lookup makes another object. -/
def MissingIs (i : Nat × PStr × St) (r : R V × St) : Prop := let (d, key, s) := i
  ∃ f : Fr, r.1 = .ok (.st s.frs.length) ∧ r.2.frs = s.frs ++ [f] ∧ Registered s.sds r.2.sds d s.frs.length ∧ f.isRef = false ∧ f.node = .name key ∧ f.globals = (s.sd d).globals ∧ f.owner = (s.sd d).owner ∧ f.isClass = (s.sd d).isClass ∧
    f.sd = some d ∧ f.extra = none ∧ f.cell = .none ∧ f.isArg = .k (.bool false) ∧ f.arg = none ∧ f.module = .k .none ∧ f.code = none ∧ f.cache = none
theorem missingE : OnlyP MissingIs (fun i => missing i.1 i.2.1 i.2.2) := by
  rintro ⟨d, key, s⟩ r; unfold MissingIs missing; dsimp only; constructor
  · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    rw [registered_iff _ _ _ _ ⟨[], [], none, none, .k .none, [], 1, 1⟩] at h3
    obtain ⟨r1, ⟨r2, r3⟩⟩ := r; obtain ⟨⟩ := f; dsimp only at *; subst_vars; rfl
  · rintro rfl
    exact ⟨_, rfl, rfl, (registered_iff _ _ _ _ ⟨[], [], none, none, .k .none, [], 1, 1⟩).2 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- `create_unique_name()`: `__annotationlib_name_N__` for N = `next_id`, which grows by one; nothing else changes. -/
def NameIs (i : Nat × St) (r : R PStr × St) : Prop := r.1 = .ok (cs "__annotationlib_name_" ++ cs (toString (i.2.sd i.1).nextId) ++ cs "__") ∧ r.2.frs = i.2.frs ∧ r.2.sds.length = i.2.sds.length ∧
  ∀ j d, i.2.sds[j]? = some d → (j = i.1 → r.2.sds[j]? = some { d with nextId := d.nextId + 1 }) ∧ (j ≠ i.1 → r.2.sds[j]? = some d)
theorem nameE : OnlyP NameIs (fun i => createName i.1 i.2) := by
  rintro ⟨k, s⟩ r; unfold NameIs createName; dsimp only; constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : r.2.sds = s.sds.set k { s.sd k with nextId := (s.sd k).nextId + 1 } := by
      apply List.ext_getElem?; intro j
      cases hj : s.sds[j]? with
      | none => rw [List.getElem?_eq_none_iff] at hj; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]
      | some d =>
        by_cases h : j = k
        · subst h; rw [(h4 j d hj).1 rfl]; have := (List.getElem?_eq_some_iff.1 hj).1; rw [List.getElem?_set_self this]; simp [St.sd, List.getD, hj]
        · rw [(h4 j d hj).2 h, List.getElem?_set_ne (Ne.symm h), hj]
    obtain ⟨r1, ⟨r2, r3⟩⟩ := r; dsimp only at *; subst h1 h2 this; rfl
  · rintro rfl; refine ⟨rfl, rfl, by simp [St.setSd], fun j d hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · subst h; have := (List.getElem?_eq_some_iff.1 hj).1; show (s.sds.set j _)[j]? = _; rw [List.getElem?_set_self this]; simp [St.sd, List.getD, hj]
    · show (s.sds.set k _)[j]? = _; rw [List.getElem?_set_ne (Ne.symm h), hj]
/-- What `transmogrify` makes of a stringifier `f`: a ForwardRef without `__stringifier_dict__`; a single name is `__arg__`, and then there is no tree; `cells` is the `__cell__` if there was none; all other slots stay. -/
def RefOf (cells : Cell) (f g : Fr) : Prop := g.isRef = true ∧ g.sd = none ∧ (∀ s, f.node = .name s → g.arg = some s ∧ g.node = .none) ∧ ((∀ s, f.node ≠ .name s) → g.arg = f.arg ∧ g.node = f.node) ∧
  (f.cell = .none → g.cell = cells) ∧ (f.cell ≠ .none → g.cell = f.cell) ∧ g.isArg = f.isArg ∧ g.isClass = f.isClass ∧ g.module = f.module ∧ g.code = f.code ∧ g.globals = f.globals ∧ g.extra = f.extra ∧ g.owner = f.owner ∧ g.cache = f.cache
theorem refOfE (cells : Cell) (f g : Fr) : RefOf cells f g ↔ g = toRef cells f := by
  obtain ⟨a, b, c, d, e, f, nd, h, i, cl, k, l, m⟩ := f; obtain ⟨⟩ := g
  unfold RefOf toRef; dsimp only
  cases nd <;> by_cases h1 : cl = .none <;> by_cases h2 : cells = .none <;> simp [h1, h2] <;> grind
/-- The objects that are changed are those in `stringifiers` of the dict `d`; the number of objects, all others and all dictionaries stay. No object is twice in the list. -/
def TransIs (i : Nat × Cell × St) (r : St) : Prop := let (d, cells, s) := i
  r.sds = s.sds ∧ r.frs.length = s.frs.length ∧ ∀ j f, s.frs[j]? = some f → (j ∈ (s.sd d).made → ∃ g, RefOf cells f g ∧ r.frs[j]? = some g) ∧ (j ∉ (s.sd d).made → r.frs[j]? = some f)
theorem fold_ref (cells : Cell) : ∀ (l : List Nat) (s : St), l.Nodup → (l.foldl (fun s i => s.setFr i (toRef cells (s.fr i))) s).sds = s.sds ∧ (l.foldl (fun s i => s.setFr i (toRef cells (s.fr i))) s).frs.length = s.frs.length ∧
    ∀ j f, s.frs[j]? = some f → (l.foldl (fun s i => s.setFr i (toRef cells (s.fr i))) s).frs[j]? = some (if j ∈ l then toRef cells f else f)
  | [], s, _ => ⟨rfl, rfl, fun j f h => by simpa using h⟩
  | a :: l, s, hn => by
    obtain ⟨h1, h2, h3⟩ := fold_ref cells l (s.setFr a (toRef cells (s.fr a))) (List.nodup_cons.1 hn).2
    refine ⟨h1, by rw [List.foldl_cons, h2]; simp [St.setFr], fun j f h => ?_⟩
    have hlt := (List.getElem?_eq_some_iff.1 h).1
    rw [List.foldl_cons]; by_cases hj : j = a
    · subst hj; rw [h3 j (toRef cells f) (by show (s.frs.set j _)[j]? = _; rw [List.getElem?_set_self hlt]; simp [St.fr, List.getD, h]), if_neg (List.nodup_cons.1 hn).1, if_pos (.head _)]
    · rw [h3 j f (by show (s.frs.set a _)[j]? = _; rw [List.getElem?_set_ne (Ne.symm hj), h])]; simp [hj]
theorem transE (i : Nat × Cell × St) (hn : (i.2.2.sd i.1).made.Nodup) (r : St) : TransIs i r ↔ r = transmogrify i.1 i.2.1 i.2.2 := by
  obtain ⟨d, cells, s⟩ := i; unfold TransIs transmogrify; dsimp only at *; obtain ⟨h1, h2, h3⟩ := fold_ref cells (s.sd d).made s hn
  simp only [refOfE, exists_eq_left]
  constructor
  · rintro ⟨k1, k2, k3⟩
    have : r.frs = ((s.sd d).made.foldl (fun s i => s.setFr i (toRef cells (s.fr i))) s).frs := by
      apply List.ext_getElem?; intro j
      cases hj : s.frs[j]? with
      | none => rw [List.getElem?_eq_none_iff] at hj; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      | some f =>
        rw [h3 j f hj]; by_cases h : j ∈ (s.sd d).made
        · rw [(k3 j f hj).1 h, if_pos h]
        · rw [(k3 j f hj).2 h, if_neg h]
    rw [← h1] at k1; obtain ⟨r1, r2⟩ := r; dsimp only at this k1; subst this k1; rfl
  · rintro rfl; exact ⟨h1, h2, fun j f hj => ⟨fun h => by rw [h3 j f hj, if_pos h], fun h => by rw [h3 j f hj, if_neg h]⟩⟩

/-! ### Wrong functions -/

def n0 : New := ⟨.name (cs "x"), some 1, some 2, .k (.bool true), .cell 3, some 0, some []⟩
/-- Wrong for `__init__`: None as a node; the names dropped; the node also as `__arg__`; the owner and the globals exchanged. For `__get_ast`: a constant for a name; no tree. For the text: the name is quoted; a name is unparsed as a constant; a tree has no text. For the format: the text; another state; another exception. For the hash: one for all, and one by the tree. For the dict: `next_id` 0; the namespace not among the items; the format forgotten. For a missing name: it is stored; it is not registered; it has no globals; the same object as the one before. For the unique name: it does not count; `next_id` first grows; it is stored as a stringifier. For `transmogrify`: the name stays the tree; the cells replace a cell; it stays a stringifier; only the first object; all objects. -/
theorem dictWrong : (¬ OnlyP InitSIs (fun n => initS { n with node := if n.node = .none then .name [] else n.node }) ∧ ¬ OnlyP InitSIs (fun n => initS { n with extra := none }) ∧ ¬ OnlyP InitSIs (fun n => (initS n).map fun f => { f with arg := some [] }) ∧ ¬ OnlyP InitSIs (fun n => initS { n with owner := n.globals, globals := n.owner })) ∧
    (¬ OnlyP TreeIs (fun f => match f.node with | .name s => aStr s | _ => treeOf f) ∧ ¬ OnlyP TreeIs (fun f => match f.node with | .ast _ => .nul | _ => treeOf f) ∧ ¬ OnlyP TreeIs (fun _ => aName [])) ∧
    (¬ OnlyP (ReprSIs E0) (fun i => (reprS E0 i.1 i.2).map fun s => cs "'" ++ s ++ cs "'") ∧ ¬ OnlyP (ReprSIs E0) (fun i => E0.unparse i.2 (treeOf (i.2.fr i.1))) ∧ ¬ OnlyP (ReprSIs E0) (fun i => match (i.2.fr i.1).node with | .ast _ => .ok [] | _ => reprS E0 i.1 i.2)) ∧
    (¬ OnlyP FormatIs (fun i => (.ok i.2.1, i.2.2)) ∧ ¬ OnlyP FormatIs (fun i => (.error ("ValueError", []), i.2.2)) ∧ ¬ OnlyP FormatIs (fun i => ((format i.1 i.2.1 i.2.2).1, ⟨[], []⟩))) ∧
    (¬ HashIs (fun _ s => (.ok 0, s)) ∧ ¬ HashIs (fun i s => (.ok i, s.setFr i { isRef := false })) ∧ ¬ HashIs (fun i s => (.ok (i + 1), s))) ∧
    (let S := InitDIs; let f := fun (i : DictIn) => initD i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2; ¬ OnlyP S (fun i => { f i with nextId := 0 }) ∧ ¬ OnlyP S (fun i => { f i with items := [] }) ∧ ¬ OnlyP S (fun i => { f i with format := 1 })) ∧
    (let S := MissingIs; let f := fun (i : Nat × PStr × St) => missing i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => ((f i).1, { (f i).2 with sds := (f i).2.sds.map fun d => { d with items := d.items ++ [(i.2.1, .st i.2.2.frs.length)] } })) ∧ ¬ OnlyP S (fun i => unreg i.2.2 (f i)) ∧ ¬ OnlyP S (fun i => last (fun f => { f with globals := none }) (f i)) ∧ ¬ OnlyP S (fun i => (.ok (.st 0), i.2.2))) ∧
    (let S := NameIs; let f := fun (i : Nat × St) => createName i.1 i.2; ¬ OnlyP S (fun i => ((f i).1, i.2)) ∧ ¬ OnlyP S (fun i => ((f (i.1, (f i).2)).1, (f i).2)) ∧ ¬ OnlyP S (fun i => (.ok [], (f i).2))) ∧
    (let bad := fun (g : Nat × Cell × St → St) => ¬ ∀ i, (i.2.2.sd i.1).made.Nodup → ∀ r, TransIs i r ↔ r = g i; let ref := fun (t : Fr → Fr) (i : Nat × Cell × St) => ({ (transmogrify i.1 i.2.1 i.2.2) with frs := (transmogrify i.1 i.2.1 i.2.2).frs.map t } : St);
      bad (fun i => i.2.2) ∧ bad (ref fun f => { f with isRef := false }) ∧ bad (ref fun f => { f with cell := .dict [] }) ∧ bad (ref fun f => { f with node := .none }) ∧ bad (fun i => { i.2.2 with frs := i.2.2.frs.map (toRef i.2.1) })) := by
  have t : ∀ g : Nat × Cell × St → St, ∀ i, (i.2.2.sd i.1).made.Nodup → g i ≠ transmogrify i.1 i.2.1 i.2.2 → ¬ ∀ i, (i.2.2.sd i.1).made.Nodup → ∀ r, TransIs i r ↔ r = g i := fun g i h1 h2 h => h2 ((transE i h1 _).1 ((h i h1 _).2 rfl))
  refine ⟨⟨notOnlyP initSE { n0 with node := .none } (by decide +kernel), notOnlyP initSE n0 (by decide +kernel), notOnlyP initSE n0 (by decide +kernel), notOnlyP initSE n0 (by decide +kernel)⟩,
    ⟨notOnlyP treeE (s0.fr 0) (by decide +kernel), notOnlyP treeE (s0.fr 1) (by decide +kernel), notOnlyP treeE (s0.fr 0) (by decide +kernel)⟩,
    ⟨notOnlyP (reprSE E0) (0, s0) (by decide +kernel), notOnlyP (reprSE E0) (0, s0) (by decide +kernel), notOnlyP (reprSE E0) (1, s0) (by decide +kernel)⟩,
    ⟨notOnlyP formatE (0, [], s0) (by decide +kernel), notOnlyP formatE (0, [], s0) (by decide +kernel), notOnlyP formatE (0, [], s0) (by decide +kernel)⟩,
    ⟨fun h => absurd (h.2 0 1 s0 rfl) (by decide), fun h => absurd (h.1 0 s0) (by decide +kernel), fun h => absurd (h.1 0 s0) (by decide +kernel)⟩,
    ⟨notOnlyP initDE ([], none, none, .k .none, 3) (by decide +kernel), notOnlyP initDE ([([], .k .none)], none, none, .k .none, 3) (by decide +kernel), notOnlyP initDE ([], none, none, .k .none, 3) (by decide +kernel)⟩,
    ⟨notOnlyP missingE (0, cs "y", s0) (by decide +kernel), notOnlyP missingE (0, cs "y", s0) (by decide +kernel), notOnlyP missingE (0, cs "y", ⟨[], [initD [] (some 1) none (.k .none) 3]⟩) (by decide +kernel), notOnlyP missingE (0, cs "y", s0) (by decide +kernel)⟩,
    ⟨notOnlyP nameE (0, s0) (by decide +kernel), notOnlyP nameE (0, s0) (by decide +kernel), notOnlyP nameE (0, s0) (by decide +kernel)⟩,
    t _ (0, .cell 1, s0) (by decide +kernel) (by decide +kernel), t _ (0, .cell 1, s0) (by decide +kernel) (by decide +kernel), t _ (0, .cell 1, s0) (by decide +kernel) (by decide +kernel), t _ (0, .cell 1, s0) (by decide +kernel) (by decide +kernel), t _ (0, .cell 1, s0) (by decide +kernel) (by decide +kernel)⟩
/-- The state, `self`, the tree and the names. -/
abbrev MakeIn := St × Nat × A × Option Names
def MakeIs (i : MakeIn) (r : R V × St) : Prop := MadeIs i.1 i.2.1 i.2.2.1 i.2.2.2 r
theorem makeE : OnlyP MakeIs (fun i => makeNew i.2.1 i.2.2.1 i.2.2.2 i.1) := fun i r => madeE i.1 i.2.1 i.2.2.1 i.2.2.2 r
/-- Wrong for `__make_new`: not registered; the names of `self` are lost; an empty dict of names in the place of None; the cell of `self` is kept. -/
theorem makeNewWrong : (let S := MakeIs; let f := fun (i : MakeIn) => makeNew i.2.1 i.2.2.1 i.2.2.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => last (fun f => { f with extra := i.2.2.2 }) (f i)) ∧ ¬ OnlyP S (fun i => last (fun f => { f with extra := some (f.extra.getD []) }) (f i)) ∧
    ¬ OnlyP S (fun i => last (fun f => { f with cell := .cell 0 }) (f i))) :=
  ⟨notOnlyP makeE (s0, 0, .nul, none) (by decide +kernel), notOnlyP makeE (s0, 1, .nul, none) (by decide +kernel), notOnlyP makeE (s0, 0, .nul, none) (by decide +kernel), notOnlyP makeE (s0, 0, .nul, none) (by decide +kernel)⟩
def DictRow : Prop := (OnlyP InitSIs initS ∧ OnlyP TreeIs treeOf ∧ (∀ E, OnlyP (ReprSIs E) (fun i => reprS E i.1 i.2)) ∧ OnlyP FormatIs (fun i => format i.1 i.2.1 i.2.2) ∧ HashIs hashS ∧ OnlyP MakeIs (fun i => makeNew i.2.1 i.2.2.1 i.2.2.2 i.1) ∧
  OnlyP InitDIs (fun i => initD i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP MissingIs (fun i => missing i.1 i.2.1 i.2.2) ∧ OnlyP NameIs (fun i => createName i.1 i.2) ∧ (∀ i : Nat × Cell × St, (i.2.2.sd i.1).made.Nodup → ∀ r, TransIs i r ↔ r = transmogrify i.1 i.2.1 i.2.2)) ∧ (type_of% dictWrong) ∧ (type_of% makeNewWrong)
theorem dictRow_proven : DictRow := ⟨⟨initSE, treeE, reprSE, formatE, (hashE _).2 rfl, makeE, initDE, missingE, nameE, transE⟩, dictWrong, makeNewWrong⟩
end PyLean.CoreLibs.AnnotLib
