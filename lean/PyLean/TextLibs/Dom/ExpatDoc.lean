import PyLean.TextLibs.Dom.ExpatLaw

/-!
A whole document: what `parseString` gives for the calls that expat makes for an XML declaration, comments and processing instructions, a DOCTYPE with its declarations, and the content after it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- What stands in an internal subset -/
inductive Dl
  | ent (d : Decl) (param : Bool)
  | nota (d : Decl)
  | elem (name : T) (ctype : Nat)
  | att (elem name type : T) (dflt : Option T) (req : Bool)
  | com (d : T)
  | pi (target data : T)
def Dl.ev : Dl → Ev
  | .ent d p => .entity d.name p d.value d.sys d.pub d.nota
  | .nota d => .notation d.name d.sys d.pub
  | .elem n t => .elDecl n t
  | .att e n t d r => .attDecl e n t d r
  | .com d => .com d
  | .pi t d => .pi t d
structure Dtd where
  name : T
  sys : Option T
  pub : Option T
  /-- the declarations between the brackets, if there are brackets -/
  sub : Option (List Dl)
  /-- the text between the brackets, in the pieces in which expat reports it when nobody asks for declarations -/
  raw : List T := []
/-- A document: the XML declaration, comments and processing instructions before the DOCTYPE, the DOCTYPE, and all that follows -/
structure Dc where
  decl : Option (Option T × Option T × Int)
  before : Ct
  dt : Option Dtd
  after : Ct
def Dtd.evs (d : Dtd) : List Ev := .startDt d.name d.sys d.pub d.sub.isSome :: ((d.sub.getD []).map Dl.ev ++ [.endDt])
def Dc.evs (D : Dc) : List Ev := (match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ (events D.before ++ ((match D.dt with | some d => d.evs | none => []) ++ events D.after))
/-- The calls that expat makes for the document to `InternalSubsetExtractor` -/
def Dc.xevs (D : Dc) : List XEv := (match D.dt with | some d => [.startDt d.sub.isSome] ++ (if d.sub.isSome = true then d.raw.map .default ++ [.endDt] else []) | none => []) ++ [.start]
/-- No element -/
def Misc : Ct → Prop
  | .nil => True
  | .com _ r | .pi _ _ r => Misc r
  | _ => False

/-! ### What the declarations say -/
/-- The general entities, in order; none when the option leaves them out -/
def entsOf (o : Opt) (ds : List Dl) : List Decl := if o.entities = true then ds.filterMap fun | .ent d false => some d | _ => none else []
def notsOf (ds : List Dl) : List Decl := ds.filterMap fun | .nota d => some { d with nota := none, value := none } | _ => none
/-- The attributes that are declared for the element q -/
def attsFor (q : T) (ds : List Dl) : List (T × T × Option T × Bool) := ds.filterMap fun | .att e n t d r => if e = q then some (n, t, d, r) else none | _ => none
/-- The content types that are declared for the element q -/
def modelsFor (q : T) (ds : List Dl) : List Nat := ds.filterMap fun | .elem n t => if n = q then some t else none | _ => none
/-- The table has, for each element name: nothing when no declaration names it, and else its declared attributes in order and its content type. -/
def TableOk (I : List (T × Info)) (ds : List Dl) : Prop := ∀ q, getInfo q I = if attsFor q ds = [] ∧ modelsFor q ds = [] then none else some { attrs := attsFor q ds, model := (modelsFor q ds).head? }
def Twice (ds : List Dl) : Prop := ∃ q, 2 ≤ (modelsFor q ds).length
def Dc.decls (D : Dc) : List Dl := match D.dt with | some d => d.sub.getD [] | none => []

theorem getInfo_set (n : T) (i : Info) (q : T) : ∀ I, getInfo q (setInfo n i I) = if q = n then some i else getInfo q I
  | [] => by unfold setInfo getInfo; by_cases h : q = n
             · subst h; simp
             · rw [if_neg h, if_neg (fun e => h e.symm)]; rfl
  | (m, j) :: r => by
    unfold setInfo
    by_cases hm : m = n
    · subst hm; rw [if_pos rfl]; unfold getInfo
      by_cases h : q = m
      · subst h; simp
      · rw [if_neg h, if_neg (fun e => h e.symm), if_neg (fun e => h e.symm)]
    · rw [if_neg hm]; unfold getInfo
      by_cases h : m = q
      · subst h; rw [if_pos rfl, if_neg hm, if_pos rfl]
      · rw [if_neg h, if_neg h]; exact getInfo_set n i q r
/-- The state inside the brackets -/
structure InDt (o : Opt) (s : B) : Prop where
  dt : hasDt s = true
  ent : s.ent = o.entities
  nota : s.nota = true
  com : s.com = false
  pi : s.pi = false
theorem decl_step {o : Opt} (hf : o.flt = none) (I0 : List (T × Info)) {s : B} (K : InDt o s) (ds : List Dl) (T0 : TableOk s.info ds) (d : Dl) (e : Twice (ds ++ [d]) → False) :
    ∃ s1, on o d.ev s = Xb.ok s1 ∧ s1 = { s with info := s1.info, ents := s.ents ++ entsOf o [d], nots := s.nots ++ notsOf [d] } ∧ TableOk s1.info (ds ++ [d]) := by
  have ap : ∀ q, attsFor q (ds ++ [d]) = attsFor q ds ++ attsFor q [d] ∧ modelsFor q (ds ++ [d]) = modelsFor q ds ++ modelsFor q [d] := fun q => ⟨List.filterMap_append, List.filterMap_append⟩
  have same : (∀ q, attsFor q [d] = [] ∧ modelsFor q [d] = []) → TableOk s.info (ds ++ [d]) := fun h q => by rw [(ap q).1, (ap q).2, (h q).1, (h q).2, List.append_nil, List.append_nil]; exact T0 q
  have hdt := K.dt
  cases d with
  | ent d p =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.ent = true then onEntity o ⟨d.name, d.pub, d.sys, d.nota, d.value⟩ p s else _) = _ ∧ _
    by_cases h : o.entities = true
    · rw [if_pos (by rw [K.ent, h])]; unfold onEntity
      cases p with
      | true => rw [if_pos (.inl rfl)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
      | false => rw [if_neg (by simp [h]), if_neg (by rw [hdt]; simp), hf]; exact ⟨_, rfl, by cases s; simp [entsOf, notsOf, h], t⟩
    · rw [if_neg (by rw [K.ent]; exact h)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf, h], t⟩
  | nota d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.nota = true then onNotation o ⟨d.name, d.pub, d.sys, none, none⟩ s else _) = _ ∧ _
    rw [if_pos K.nota]; unfold onNotation; rw [if_neg (by rw [hdt]; simp), hf]
    exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | com d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.com = true then _ else _) = _ ∧ _
    rw [if_neg (by rw [K.com]; simp)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | pi x d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.pi = true then _ else _) = _ ∧ _
    rw [if_neg (by rw [K.pi]; simp)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | att el n ty df r =>
    refine ⟨_, rfl, by cases s; simp [entsOf, notsOf], fun q => ?_⟩
    dsimp only
    rw [getInfo_set, (ap q).1, (ap q).2]
    have m0 : modelsFor q [.att el n ty df r] = [] := rfl
    have a0 : attsFor q [.att el n ty df r] = if el = q then [(n, ty, df, r)] else [] := by
      by_cases h : el = q <;> simp [attsFor, h]
    rw [m0, a0, List.append_nil]
    by_cases h : q = el
    · subst h; rw [if_pos rfl, if_pos rfl, if_neg (by simp), T0 q]
      by_cases h2 : attsFor q ds = [] ∧ modelsFor q ds = []
      · rw [if_pos h2, h2.1, h2.2]; rfl
      · rw [if_neg h2]; rfl
    · rw [if_neg h, if_neg (show ¬el = q from fun e => h e.symm), List.append_nil]; exact T0 q
  | elem n t =>
    have m0 : ∀ q, modelsFor q [.elem n t] = if n = q then [t] else [] := fun q => by by_cases h : n = q <;> simp [modelsFor, h]
    have a0 : ∀ q, attsFor q [.elem n t] = [] := fun q => rfl
    have mn : modelsFor n ds = [] := by
      cases h : modelsFor n ds with
      | nil => rfl
      | cons a l => exact (e ⟨n, by rw [(ap n).2, m0, if_pos rfl, h]; simp⟩).elim
    show ∃ s1, onElDecl n t s = _ ∧ _
    unfold onElDecl
    have key : ∀ i : Info, i.attrs = attsFor n ds → i.model = some t → TableOk (setInfo n i s.info) (ds ++ [.elem n t]) := fun i h1 h2 q => by
      rw [getInfo_set, (ap q).1, (ap q).2, m0, a0, List.append_nil]
      by_cases h : q = n
      · subst h; rw [if_pos rfl, if_pos rfl, if_neg (by simp), mn, ← h1]; cases i; simp only at h2; subst h2; rfl
      · rw [if_neg h, if_neg (show ¬n = q from fun e => h e.symm), List.append_nil]; exact T0 q
    have hh := T0 n; rw [mn] at hh
    by_cases ha : attsFor n ds = []
    · rw [if_pos ⟨ha, rfl⟩] at hh; rw [hh]
      exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], key _ ha.symm rfl⟩
    · rw [if_neg (fun h => ha h.1)] at hh; rw [hh]; dsimp only
      rw [if_neg (by simp)]
      exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], key _ rfl rfl⟩
theorem twice_mono {ds : List Dl} (es : List Dl) (h : Twice ds) : Twice (ds ++ es) := by
  obtain ⟨q, h⟩ := h; refine ⟨q, ?_⟩; rw [show modelsFor q (ds ++ es) = modelsFor q ds ++ modelsFor q es from List.filterMap_append, List.length_append]; omega
theorem entsOf_append (o : Opt) (a b : List Dl) : entsOf o (a ++ b) = entsOf o a ++ entsOf o b := by unfold entsOf; split; exact List.filterMap_append; rfl
theorem decls_ok {o : Opt} (hf : o.flt = none) : ∀ (es ds : List Dl) (s : B), InDt o s → TableOk s.info ds → ¬Twice (ds ++ es) →
    ∃ s1, run o (es.map Dl.ev) s = Xb.ok s1 ∧ s1 = { s with info := s1.info, ents := s.ents ++ entsOf o es, nots := s.nots ++ notsOf es } ∧ TableOk s1.info (ds ++ es)
  | [], ds, s, K, T0, _ => ⟨s, rfl, by cases s; simp [entsOf, notsOf], by simpa using T0⟩
  | d :: es, ds, s, K, T0, nt => by
    have e0 : ds ++ d :: es = ds ++ [d] ++ es := by simp
    obtain ⟨a, a1, a2, a3⟩ := decl_step hf s.info K ds T0 d fun h => nt (e0 ▸ twice_mono es h)
    have K' : InDt o a := by rw [a2]; exact ⟨K.dt, K.ent, K.nota, K.com, K.pi⟩
    obtain ⟨b, b1, b2, b3⟩ := decls_ok hf es (ds ++ [d]) a K' a3 (by rw [← e0]; exact nt)
    refine ⟨b, by rw [List.map_cons, run_cons o _ _ a1, b1], ?_, by rw [e0]; exact b3⟩
    have h1 : entsOf o (d :: es) = entsOf o [d] ++ entsOf o es := entsOf_append o [d] es
    have h2 : notsOf (d :: es) = notsOf [d] ++ notsOf es := List.filterMap_append (l := [d])
    rw [b2, a2, h1, h2]; simp
/-- A second ELEMENT declaration for a name: AssertionError without a text. The heap is as it was. -/
theorem decls_twice {o : Opt} (hf : o.flt = none) (r : List Ev) : ∀ (es ds : List Dl) (s : B), InDt o s → TableOk s.info ds → ¬Twice ds → Twice (ds ++ es) →
    ∃ s1, run o (es.map Dl.ev ++ r) s = fail (asrt none) s1 ∧ s1.h = s.h ∧ s1.live = s.live ∧ s1.doc = s.doc
  | [], ds, s, K, T0, n1, n2 => absurd (by simpa using n2) n1
  | d :: es, ds, s, K, T0, n1, n2 => by
    have e0 : ds ++ d :: es = ds ++ [d] ++ es := by simp
    by_cases nt : Twice (ds ++ [d])
    · obtain ⟨q, hq⟩ := nt
      have a0 : (modelsFor q ds).length < 2 := Nat.lt_of_not_le fun h => n1 ⟨q, h⟩
      rw [show modelsFor q (ds ++ [d]) = modelsFor q ds ++ modelsFor q [d] from List.filterMap_append, List.length_append] at hq
      cases d with
      | elem n t =>
        have m0 : modelsFor q [.elem n t] = if n = q then [t] else [] := by by_cases h : n = q <;> simp [modelsFor, h]
        rw [m0] at hq
        by_cases h : n = q
        · subst h
          rw [if_pos rfl] at hq
          have h1 := T0 n
          have ne : modelsFor n ds ≠ [] := fun h => by rw [h] at hq; simp at hq
          rw [if_neg (fun h => ne h.2)] at h1
          have e1 : on o (Dl.elem n t).ev s = fail (asrt none) s := by
            show onElDecl n t s = _
            unfold onElDecl; rw [h1]; dsimp only; rw [if_pos]
            intro h; exact ne (List.head?_eq_none_iff.1 h)
          exact ⟨s, by rw [List.map_cons, List.cons_append, run, e1]; rfl, rfl, rfl, rfl⟩
        · rw [if_neg h] at hq; simp at hq; omega
      | _ => simp [modelsFor] at hq; simp [modelsFor] at a0; omega
    · obtain ⟨a, a1, a2, a3⟩ := decl_step hf s.info K ds T0 d nt
      have K' : InDt o a := by rw [a2]; exact ⟨K.dt, K.ent, K.nota, K.com, K.pi⟩
      obtain ⟨b, b1, b2⟩ := decls_twice hf r es (ds ++ [d]) a K' a3 nt (by rw [← e0]; exact n2)
      exact ⟨b, by rw [List.map_cons, List.cons_append, run_cons o _ _ a1, b1], b2.1.trans (by rw [a2]), b2.2.1.trans (by rw [a2]), b2.2.2.trans (by rw [a2])⟩

/-! ### The DOCTYPE and the document -/
theorem com_fin {o : Opt} (hf : o.flt = none) (d : T) (s : B) : (on o (.com d) s).2.finE = s.finE := by
  show (if s.com = true then onCom o d s else Xb.ok s).2.finE = _
  split
  · unfold onCom put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
  · rfl
theorem pi_fin {o : Opt} (hf : o.flt = none) (t d : T) (s : B) : (on o (.pi t d) s).2.finE = s.finE := by
  show (if s.pi = true then onPi o t d s else Xb.ok s).2.finE = _
  split
  · unfold onPi put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
  · rfl
theorem step_fin {o : Opt} {e : Ev} {r : List Ev} {s s' : B} (h : run o (e :: r) s = Xb.ok s') : ∃ a, on o e s = Xb.ok a ∧ run o r a = Xb.ok s' := by
  rw [run] at h
  generalize on o e s = x at h ⊢
  obtain ⟨x, a⟩ := x
  cases x with
  | error e => cases h
  | ok u => exact ⟨a, rfl, h⟩
theorem misc_fin {o : Opt} (hf : o.flt = none) (t : Ct) : ∀ (s s' : B), Misc t → run o (events t) s = Xb.ok s' → s'.finE = s.finE := by
  induction t with
  | nil => intro s s' _ h; injection h with _ h; rw [← h]
  | com d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := com_fin hf d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | pi x d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := pi_fin hf x d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | el => intro _ _ m; exact m.elim
  | text => intro _ _ m; exact m.elim
  | cdata => intro _ _ m; exact m.elim
theorem misc_live {o : Opt} (hf : o.flt = none) (t : Ct) : ∀ (s s' : B), Misc t → run o (events t) s = Xb.ok s' → s'.live = s.live := by
  have hc : ∀ d s, (on o (.com d) s).2.live = s.live := fun d s => by
    show (if s.com = true then onCom o d s else Xb.ok s).2.live = _
    split
    · unfold onCom put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
    · rfl
  have hp : ∀ t d s, (on o (.pi t d) s).2.live = s.live := fun t d s => by
    show (if s.pi = true then onPi o t d s else Xb.ok s).2.live = _
    split
    · unfold onPi put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
    · rfl
  induction t with
  | nil => intro s s' _ h; injection h with _ h; rw [← h]
  | com d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := hc d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | pi x d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := hp x d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | el => intro _ _ m; exact m.elim
  | text => intro _ _ m; exact m.elim
  | cdata => intro _ _ m; exact m.elim
/-- The node of the DOCTYPE. Its name is what stands behind the first colon (`DocumentType.__init__` splits it). -/
def dtNode (d : Dtd) (doc : Nat) : Nd := { ty := 10, name := (nssplit d.name).2, pub := d.pub, sys := d.sys, noName := decide (d.name = []), doc := some doc }
theorem startDt_eq {o : Opt} (hf : o.flt = none) (s : B) (d : Dtd) (doc : Nat) (hd : s.doc = doc) (g : H) (hg : appendRaw doc s.h.top (alloc (dtNode d doc) s.h).2 = g) :
    on o (.startDt d.name d.sys d.pub d.sub.isSome) s = Xb.ok (if d.sub.isSome = true then { s with h := g.upd doc fun x => { x with doctype := some s.h.top }, com := false, pi := false, endDt := true, ents := [], nots := [] } else { s with h := g.upd doc fun x => { x with doctype := some s.h.top } }) := by
  subst hd hg
  show onStartDt o _ _ _ _ s = _
  unfold onStartDt createDocumentType
  rw [hf]
  show andThen (Xb.ok { s with h := (appendRaw s.doc s.h.top ((alloc _ s.h).2.upd s.h.top _)).upd s.doc _ }) _ = _
  rw [upd_alloc, andThen_ok]
  split <;> rfl
/-- What changes in the Document itself keeps all links. -/
theorem docUpd_ok {lw : Nat} {o : Opt} {s : B} {c : Nat} (K : Ok lw o s c) (f : Nd → Nd) (hf : ∀ x, (f x).ty = x.ty ∧ (f x).kids = x.kids ∧ (f x).parent = x.parent ∧ (f x).prev = x.prev ∧ (f x).next = x.next) : Ok lw o { s with h := s.h.upd c f } c := by
  have e : ∀ y, ((s.h.upd c f).nd y).ty = (s.h.nd y).ty ∧ ((s.h.upd c f).nd y).kids = (s.h.nd y).kids ∧ ((s.h.upd c f).nd y).parent = (s.h.nd y).parent ∧ ((s.h.upd c f).nd y).prev = (s.h.nd y).prev ∧ ((s.h.upd c f).nd y).next = (s.h.nd y).next := fun y => by
    rw [upd_nd]; split; exact hf _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨K.cur, K.lt, K.good.ext (Nat.le_refl _) (fun y _ => e y) fun y hy => ?_, ?_, ?_, ?_, K.crut, K.chars, K.pi, K.com, K.cds, K.cd, K.nsq, K.fin, K.atts.keep (c := c) (Nat.le_refl _) K.c2 (fun h => K.cl (by rw [h]; rfl)) (e c).1 (fun y _ yc _ => .inl (by show norm ((s.h.upd c f).nd y) = _; rw [upd_nd, if_neg yc])) (fun y _ _ => (e y).1) fun x x1 x2 _ => absurd (show x < s.h.top from x2) (by omega)⟩
  · have f := e y; have a := K.good.free y hy; have b := K.good.links_.free y a.1
    exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
  · show childTypes ((s.h.upd c f).nd c).ty ≠ []; rw [(e c).1]; exact K.cl
  · show ((s.h.upd c f).nd c).ty ≠ 2; rw [(e c).1]; exact K.c2
  · show c ∉ ((s.h.upd c f).nd c).kids; rw [(e c).2.1]; exact K.cc

/-! ### A builder before and after a parse -/
/-- The state between two parses: there is no parser; the document is a Document without anything in it, and it is the current node; its table is empty; no CDATA section is open and no namespace declaration waits. `_finish_end_element` may be `id` from an earlier parse, and the heap may have any other nodes. -/
structure Ready (s : B) : Prop where
  live : s.live = false
  doc : s.h.nd s.doc = { ty := 9, name := cs "#document" }
  lt : s.doc < s.h.top
  good : Good s.h
  cur : s.cur = some s.doc
  info : s.info = []
  ents : s.ents = [] ∧ s.nots = []
  cd : s.cd = false
  nsq : s.nsq = []
/-- What a DOCTYPE says about its internal subset, as text: all line ends are \n. -/
def lineEnds : T → T
  | 13 :: 10 :: r => 10 :: lineEnds r
  | c :: r => (if c = 13 then 10 else c) :: lineEnds r
  | [] => []
/-- None without brackets, and else the text between them -/
def Dc.sub (D : Dc) : Option T := D.dt.bind fun d => d.sub.map fun _ => lineEnds d.raw.flatten
/-- The options for a builder whose `_finish_end_element` is `id` already: white text stays. -/
def Opt.used (o : Opt) (s : B) : Opt := if s.finE = true then { o with white := true } else o
/-- The result r of a builder that was in the state s, and is in the state t after it. The Document is the one of s, now with the XML declaration in its fields; its children are the nodes l1 for what stands before the DOCTYPE, the DocumentType, and the nodes l2 for the content after it; all these are new. Parents and siblings agree with the lists of children everywhere (`Good`), each new Attr belongs to the Document and has its Text (`AttsOk`), and nothing else that was there has changed. -/
structure DocBuilt (o : Opt) (D : Dc) (s t : B) (r : Got) : Prop where
  doc : r.doc = s.doc
  good : Good t.h
  top : s.h.top ≤ t.doc ∧ t.doc < t.h.top
  old : ∀ y < s.h.top, y ≠ s.doc → norm (t.h.nd y) = norm (s.h.nd y)
  ents : r.ents = entsOf o D.decls
  nots : r.nots = notsOf D.decls
  info : TableOk r.info D.decls
  atts : AttsOk s.h.top s.doc t.h
  tree : ∃ (l1 l2 : List Nat) (dn : Option Nat), (t.h.nd s.doc).kids = l1 ++ dn.toList ++ l2 ∧
    Desc t.h (IsD s.doc) s.h.top t.doc l1 (treeOf o [] none D.before) ∧ Desc t.h (IsD s.doc) s.h.top t.doc l2 (treeOf o r.info none D.after) ∧
    norm { t.h.nd s.doc with kids := [] } = norm { ty := 9, name := cs "#document", ver := D.decl.bind (·.1), enc := D.decl.bind (·.2.1), alone := D.decl.bind fun d => if d.2.2 ≥ 0 then some (decide (d.2.2 ≠ 0)) else none, doctype := dn } ∧
    (match D.dt, dn with
      | none, none => True
      | some d, some n => s.h.top ≤ n ∧ n < t.doc ∧ lk (t.h.nd n) = lk { dtNode d s.doc with sub := D.sub }
      | _, _ => False)
/-- What the builder is after a parse: ready again, with a new Document of its own; `_finish_end_element` is `id` if it was, and else only if the DTD declared no element type and no attribute (with whitespace_in_element_content on it makes no difference). -/
structure Closed (o : Opt) (s t : B) (r : Got) : Prop where
  ready : Ready t
  stay : s.finE = true → t.finE = true
  fin : o.white = false → t.finE = true → s.finE = true ∨ r.info = []
/-- parseString without a filter, for a new builder or one that has been used. Two ELEMENT declarations for one name: a bare AssertionError; the parser and the unfinished document stay. Else the document. -/
def DocLaw (p : Opt → List Ev → List XEv → B → Except E Got × B) : Prop := ∀ (o : Opt) (D : Dc) (s : B), o.flt = none → Ready s → Misc D.before → CtOk o D.after →
  (¬Twice D.decls → ∃ r t, p o D.evs D.xevs s = (.ok r, t) ∧ DocBuilt (o.used s) D s t r ∧ Closed o s t r) ∧
  (Twice D.decls → ∃ t, p o D.evs D.xevs s = (.error ⟨"AssertionError", []⟩, t) ∧ t.live = true ∧ t.doc = s.doc ∧ ∀ y < s.h.top, y ≠ s.doc → norm (t.h.nd y) = norm (s.h.nd y))

/-! ### The internal subset -/
theorem crlf_lineEnds : ∀ t : T, (crlf t).map (fun c => if c = 13 then 10 else c) = lineEnds t := by
  intro t
  fun_induction crlf t with
  | case1 r ih => rw [lineEnds, List.map_cons, ih]; rfl
  | case2 c r h ih =>
    rw [List.map_cons, ih, lineEnds]
    exact h
  | case3 => rfl
/-- The extractor, whatever its field `subset` was: a DOCTYPE with brackets gives the text between them, in one, with all line ends \n, and nothing after it is looked at; without brackets, and without a DOCTYPE, the field stays (None for a new one). An error of expat goes on; the field is the list of the texts so far. -/
def ExtractLaw (p : List XEv → Sub → Except E Unit × Sub) : Prop := ∀ (x : Sub) (ts : List T) (r : List XEv),
  p (.startDt true :: (ts.map .default ++ .endDt :: r)) x = (.ok (), .text (lineEnds ts.flatten)) ∧ p (.startDt false :: r) x = (.ok (), x) ∧ p (.start :: r) x = (.ok (), x) ∧
  ∀ e, e ≠ escape → p (.bad e :: r) x = (.error e, x) ∧ p (.startDt true :: (ts.map .default ++ .bad e :: r)) x = (.error e, .parts ts)
theorem runX_texts (r : List XEv) : ∀ (ts l : List T), runX (ts.map .default ++ r) (true, .parts l) = runX r (true, .parts (l ++ ts))
  | [], l => by simp
  | t :: ts, l => by rw [List.map_cons, List.cons_append, runX]; show runX _ (true, .parts (l ++ [t])) = _; rw [runX_texts r ts]; simp
theorem extractLaw_proven : ExtractLaw extract := by
  intro x ts r
  refine ⟨?_, by unfold extract runX onX; dsimp only; rw [if_pos rfl], by unfold extract runX onX; dsimp only; rw [if_pos rfl], fun e he => ⟨by unfold extract runX onX; dsimp only; rw [if_neg he], ?_⟩⟩
  · unfold extract; rw [runX]
    show (match runX (ts.map .default ++ .endDt :: r) (true, .parts []) with | (.ok (), x) => _ | (.error e, x) => _) = _
    rw [runX_texts, runX, onX, if_pos rfl]; dsimp only
    rw [if_pos rfl, crlf_lineEnds, List.nil_append]
  · unfold extract; rw [runX]
    show (match runX (ts.map .default ++ .bad e :: r) (true, .parts []) with | (.ok (), x) => _ | (.error e, x) => _) = _
    rw [runX_texts, runX, onX]; dsimp only
    rw [if_neg he, List.nil_append]
theorem setup_none (D : Dc) {s : B} (h : (s.h.nd s.doc).doctype = none) : setupSubset D.xevs s = Xb.ok s := by unfold setupSubset; rw [h]
theorem setup_some {D : Dc} {d : Dtd} (hd : D.dt = some d) {s : B} {n : Nat} (h : (s.h.nd s.doc).doctype = some n) : setupSubset D.xevs s = Xb.ok { s with h := s.h.upd n fun x => { x with sub := D.sub } } := by
  cases hs : d.sub with
  | none =>
    have e1 : D.sub = none := by unfold Dc.sub; rw [hd]; simp [hs]
    have e2 : D.xevs = .startDt false :: [.start] := by unfold Dc.xevs; rw [hd]; simp [hs]
    have := (extractLaw_proven .none [] [.start]).2.1
    unfold setupSubset; rw [h, e1, e2]; dsimp only; rw [this]
  | some l =>
    have e1 : D.sub = some (lineEnds d.raw.flatten) := by unfold Dc.sub; rw [hd]; simp [hs]
    have e2 : D.xevs = .startDt true :: (d.raw.map .default ++ .endDt :: [.start]) := by unfold Dc.xevs; rw [hd]; simp [hs]
    have := (extractLaw_proven .none d.raw [.start]).1
    unfold setupSubset; rw [h, e1, e2]; dsimp only; rw [this]

theorem misc_ok {o : Opt} : ∀ t : Ct, Misc t → CtOk o t
  | .nil, _ => trivial
  | .com _ r, h => misc_ok r h
  | .pi _ _ r, h => misc_ok r h
theorem misc_info {o : Opt} (I : List (T × Info)) : ∀ (t : Ct), Misc t → treeOf o I none t = treeOf o [] none t
  | .nil, _ => rfl
  | .com _ r, h => by unfold treeOf; rw [misc_info I r h]
  | .pi _ _ r, h => by unfold treeOf; rw [misc_info I r h]
theorem misc_last {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {o : Opt} {I : List (T × Info)} : ∀ (t : Ct) (l : List Nat), Misc t → Desc h dc lo hi l (treeOf o I none t) → ∀ x ∈ l, (h.nd x).ty ≠ 3
  | .nil, l, _, D => by unfold treeOf at D; cases D; intro x hx; cases hx
  | .com d r, l, m, D => by
    unfold treeOf at D
    split at D
    · simp only [pendTr, Tr.app] at D
      generalize ht : Tr.leaf 8 (cs "#comment") d (treeOf o I none r) = t at D
      cases D with
      | nil => cases ht
      | el => cases ht
      | leaf c r' n c1 c2 c3 c4 D =>
        injection ht with t1 t2 t3 t4; subst t4
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · rw [← t1]; decide
        · exact misc_last r _ m D x hx
    · exact misc_last r l m D
  | .pi x' d r, l, m, D => by
    unfold treeOf at D
    simp only [pendTr, Tr.app] at D
    generalize ht : Tr.leaf 7 x' d (treeOf o I none r) = t at D
    cases D with
    | nil => cases ht
    | el => cases ht
    | leaf c r' n c1 c2 c3 c4 D =>
      injection ht with t1 t2 t3 t4; subst t4
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · rw [← t1]; decide
      · exact misc_last r _ m D x hx
theorem B.ext' {x y : B} (h1 : x.h = y.h) (h2 : x.doc = y.doc) (h3 : x.cur = y.cur) (h4 : x.info = y.info) (h5 : x.cd = y.cd) (h6 : x.cont = y.cont) (h7 : x.nsq = y.nsq) (h8 : x.ents = y.ents) (h9 : x.nots = y.nots) (h10 : x.first = y.first)
    (h11 : x.crut = y.crut) (h12 : x.finE = y.finE) (h13 : x.pi = y.pi) (h14 : x.com = y.com) (h15 : x.chars = y.chars) (h16 : x.cds = y.cds) (h17 : x.ent = y.ent) (h18 : x.nota = y.nota) (h19 : x.endDt = y.endDt) (h20 : x.live = y.live) : x = y := by
  cases x; cases y; simp only at *; subst_vars; rfl
/-- The new Document, with the XML declaration -/
def doc0 (D : Dc) : Nd := { ty := 9, name := cs "#document", ver := D.decl.bind (·.1), enc := D.decl.bind (·.2.1), alone := D.decl.bind fun d => if d.2.2 ≥ 0 then some (decide (d.2.2 ≠ 0)) else none }
theorem upd_congr (h : H) (d : Nat) (f g : Nd → Nd) (e : f (h.nd d) = g (h.nd d)) : h.upd d f = h.upd d g := by
  unfold H.upd; congr 1; funext j; by_cases q : j = d
  · subst q; simp [e]
  · simp [q]
theorem upd_id (h : H) (d : Nat) (f : Nd → Nd) (e : f (h.nd d) = h.nd d) : h.upd d f = h := by
  cases h with | mk nd top => unfold H.upd; congr 1; funext j; by_cases q : j = d
                              · subst q; simp only [if_true]; exact e
                              · simp [q]
/-- As `DocBuilt`, before the builder lets the document go -/
structure Made (o : Opt) (D : Dc) (s u : B) : Prop where
  doc : u.doc = s.doc
  good : Good u.h
  top : s.h.top ≤ u.h.top
  old : ∀ y < s.h.top, y ≠ s.doc → norm (u.h.nd y) = norm (s.h.nd y)
  ents : u.ents = entsOf o D.decls
  nots : u.nots = notsOf D.decls
  info : TableOk u.info D.decls
  atts : AttsOk s.h.top s.doc u.h
  fin : u.finE = true → u.info = [] ∨ o.white = true
  nsq : u.nsq = []
  tree : ∃ (l1 l2 : List Nat) (dn : Option Nat), (u.h.nd s.doc).kids = l1 ++ dn.toList ++ l2 ∧
    Desc u.h (IsD s.doc) s.h.top u.h.top l1 (treeOf o [] none D.before) ∧ Desc u.h (IsD s.doc) s.h.top u.h.top l2 (treeOf o u.info none D.after) ∧
    norm { u.h.nd s.doc with kids := [] } = norm { doc0 D with doctype := dn } ∧
    (match D.dt, dn with
      | none, none => True
      | some d, some n => s.h.top ≤ n ∧ n < u.h.top ∧ lk (u.h.nd n) = lk { dtNode d s.doc with sub := D.sub }
      | _, _ => False)
theorem docCore (o : Opt) (D : Dc) (s : B) (hf : o.flt = none) (R : Ready s) (m0 : Misc D.before) (okA : CtOk o D.after) (hw : s.finE = true → o.white = true) :
    (¬Twice D.decls → ∃ u, andThen (run o D.evs (getParser o s)) (setupSubset D.xevs) = Xb.ok u ∧ Made o D s u) ∧
    (Twice D.decls → ∃ u, run o D.evs (getParser o s) = fail (asrt none) u ∧ u.live = true ∧ u.doc = s.doc ∧ ∀ y < s.h.top, y ≠ s.doc → norm (u.h.nd y) = norm (s.h.nd y)) := by
  -- the first state, and the XML declaration
  have hst : ∃ st, getParser o s = st ∧ st.h = s.h ∧ st.doc = s.doc ∧ st.cur = some s.doc ∧ st.info = [] ∧ st.cd = false ∧ st.nsq = [] ∧ st.ents = [] ∧ st.nots = [] ∧ st.first = true ∧ st.crut = [] ∧ st.finE = s.finE ∧ st.pi = true ∧
      st.com = o.comments ∧ st.chars = true ∧ st.cds = o.cdata ∧ st.ent = o.entities ∧ st.nota = true ∧ st.endDt = false ∧ st.live = true := by
    refine ⟨_, rfl, ?_⟩
    unfold getParser install; rw [if_neg (by rw [R.live]; decide)]
    refine ⟨rfl, rfl, R.cur, R.info, R.cd, R.nsq, R.ents.1, R.ents.2, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl⟩
    · cases o.comments <;> rfl
    · cases o.cdata <;> rfl
    · cases o.entities <;> rfl
  obtain ⟨st, e0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := hst
  rw [e0]
  have lt0 := R.lt
  generalize hd0 : s.doc = dd at *
  generalize hT : s.h.top = T at *
  have nst : st.h.nd dd = { ty := 9, name := cs "#document" } := by rw [a1, ← hd0]; exact R.doc
  have tst : st.h.top = T := by rw [a1, hT]
  have Kst : Ok T o st dd := ⟨a3, by omega, by rw [a1]; exact R.good, by rw [nst]; exact (by decide : childTypes 9 ≠ []), by rw [nst]; exact (by decide : (9 : Nat) ≠ 2), by rw [nst]; exact List.not_mem_nil, a10, a14, a12, a13, a15, a5, a6, fun h => .inr (hw (a11 ▸ h)), fun x x1 x2 => by omega⟩
  let s0 : B := { st with h := st.h.upd dd fun x => { x with ver := (doc0 D).ver, enc := (doc0 D).enc, alone := (doc0 D).alone } }
  have K0 : Ok T o s0 dd := docUpd_ok Kst _ fun x => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have n0 : s0.h.nd dd = doc0 D := by simp only [s0, upd_nd, if_true, nst]; rfl
  have old0 : ∀ y < T, y ≠ dd → s0.h.nd y = s.h.nd y := fun y hy yd => by simp only [s0, upd_nd, if_neg yd, a1]
  have R0 : ∀ r, run o ((match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ r) st = run o r s0 := by
    intro r
    cases hd : D.decl with
    | none =>
      have : s0 = st := by
        have : st.h.upd dd (fun x => { x with ver := (doc0 D).ver, enc := (doc0 D).enc, alone := (doc0 D).alone }) = st.h := upd_id _ _ _ (by rw [nst]; simp only [doc0, hd]; rfl)
        simp only [s0, this]
      rw [this]; rfl
    | some x =>
      obtain ⟨v, e, a⟩ := x
      refine run_cons o _ _ ?_
      show onXmlDecl v e a st = _
      unfold onXmlDecl; simp only [s0]; congr 1
      rw [a2]
      have := upd_congr st.h dd (fun x => { x with ver := v, enc := e, alone := if a ≥ 0 then some (decide (a ≠ 0)) else x.alone }) (fun x => { x with ver := (doc0 D).ver, enc := (doc0 D).enc, alone := (doc0 D).alone }) (by rw [nst]; simp only [doc0, hd]; rfl)
      rw [this]
  -- what stands before the DOCTYPE
  have t0 : s0.h.top = T := tst
  obtain ⟨s1, r1, S1⟩ := content_ok hf D.before s0 dd T [] none (misc_ok _ m0) K0 lt0 (Nat.le_of_eq t0.symm) ⟨[], by rw [n0]; rfl, .nil, fun _ x hx => by cases hx⟩
  have f1 := misc_fin hf _ _ _ m0 r1
  have v1 := misc_live hf _ _ _ m0 r1
  obtain ⟨l1, k1, D1⟩ := S1.kids
  rw [List.nil_append] at k1
  have i1 : s1.info = [] := S1.pre.same.info.trans a4
  have d1 : s1.doc = dd := S1.pre.same.doc.trans a2
  rw [show s0.doc = dd from a2] at D1
  have D1 : Desc s1.h (IsD dd) T s1.h.top l1 (treeOf o [] none D.before) := by rw [show s0.info = [] from a4] at D1; exact D1
  have e1 : s1.ents = [] ∧ s1.nots = [] ∧ s1.ent = o.entities ∧ s1.nota = true ∧ s1.endDt = false :=
    ⟨S1.pre.same.ents.1.trans a7, S1.pre.same.ents.2.1.trans a8, S1.pre.same.ents.2.2.1.trans a16, S1.pre.same.ents.2.2.2.1.trans a17, S1.pre.same.ents.2.2.2.2.trans a18⟩
  have nt1 := misc_last D.before l1 m0 D1
  have tp1 : T ≤ s1.h.top := by have := S1.pre.top; omega
  have o1 : ∀ y < T, y ≠ dd → norm (s1.h.nd y) = norm (s.h.nd y) := fun y hy yd => (S1.pre.far y hy yd (by rw [n0]; exact List.not_mem_nil)).trans (by rw [old0 y hy yd])
  have self1 : norm { s1.h.nd dd with kids := [] } = norm (doc0 D) := S1.pre.self.trans (by rw [n0]; rfl)
  have start : ∀ r, run o ((match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ (events D.before ++ r)) st = run o r s1 := fun r => by rw [R0, run_append o _ _ r1]
  cases hdt : D.dt with
  | none =>
    have dn : D.decls = [] := by unfold Dc.decls; rw [hdt]
    refine ⟨fun _ => ?_, fun ⟨q, hq⟩ => by rw [dn] at hq; simp [modelsFor] at hq⟩
    obtain ⟨s2, r2, S2⟩ := content_ok hf D.after s1 dd s1.h.top l1 none okA S1.ok S1.ok.lt (Nat.le_refl _) ⟨[], by simpa using k1, .nil, fun _ x hx => nt1 x (List.mem_of_getLast? hx)⟩
    obtain ⟨l2, k2, D2⟩ := S2.kids
    have tp2 := S2.pre.top
    have self2 : norm { s2.h.nd dd with kids := [] } = norm (doc0 D) := S2.pre.self.trans self1
    have hnd : (s2.h.nd dd).doctype = none := congrArg Nd.doctype self2
    have dd2 : s2.doc = dd := S2.pre.same.doc.trans d1
    refine ⟨s2, ?_, by rw [dd2, hd0], S2.ok.good, by omega, fun y hy yd => ?_, ?_, ?_, ?_, by rw [hd0, hT, ← dd2]; exact S2.ok.atts, S2.ok.fin, S2.ok.nsq, l1, l2, none, by rw [hd0, k2]; simp, ?_, ?_, by rw [hd0]; exact self2, ?_⟩
    · unfold Dc.evs; rw [hdt, start, List.nil_append, r2]; exact setup_none D (by rw [dd2]; exact hnd)
    · rw [hT] at hy; rw [hd0] at yd
      exact (S2.pre.far y (by omega) yd (by rw [k1]; exact fun hm => by have := D1.mem y hm; omega)).trans (o1 y hy yd)
    · rw [S2.pre.same.ents.1, e1.1, dn]; unfold entsOf; split <;> rfl
    · rw [S2.pre.same.ents.2.1, e1.2.1, dn]; rfl
    · rw [S2.pre.same.info, i1, dn]; intro q; rfl
    · rw [hd0, hT]; exact D1.frame (Nat.le_refl _) (by omega) fun x x1 x2 => S2.pre.lk_ x x2 (by omega)
    · rw [hd0, hT]; rw [d1] at D2; rw [S2.pre.same.info]; exact D2.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl
    · rw [hdt]; trivial
  | some d =>
    -- the DocumentType is put into the document
    obtain ⟨_, K2, P2, k2, tp2, lx2, pa2⟩ := node_step S1.ok (dtNode d dd) rfl (by show (10 : Nat) ≠ 2; decide) ⟨rfl, rfl, rfl⟩
    generalize hg : appendRaw dd s1.h.top (alloc (dtNode d dd) s1.h).2 = g2 at K2 P2 k2 tp2 lx2 pa2
    have K3 := docUpd_ok K2 (fun x => { x with doctype := some s1.h.top }) fun x => ⟨rfl, rfl, rfl, rfl, rfl⟩
    let g3 := g2.upd dd fun x => { x with doctype := some s1.h.top }
    have g3n : ∀ y, y ≠ dd → g3.nd y = g2.nd y := fun y hy => if_neg hy
    have g3d : g3.nd dd = { g2.nd dd with doctype := some s1.h.top } := if_pos rfl
    let a : B := { s1 with h := g3 }
    let b : B := if d.sub.isSome = true then { a with com := false, pi := false, endDt := true, ents := [], nots := [] } else a
    have es : ∀ r, run o (Ev.startDt d.name d.sys d.pub d.sub.isSome :: r) s1 = run o r b := by
      intro r
      exact run_cons o _ _ (startDt_eq hf s1 d dd d1 g2 hg)
    have dn : D.decls = d.sub.getD [] := by unfold Dc.decls; rw [hdt]
    have ltk : dd < s1.h.top := S1.ok.lt
    have oldg : ∀ y < T, y ≠ dd → norm (g3.nd y) = norm (s.h.nd y) := fun y hy yd => by
      rw [g3n y yd]
      exact (P2.far y (by omega) yd (by rw [k1]; exact fun hm => by have := D1.mem y hm; omega)).trans (o1 y hy yd)
    -- the declarations, and the end of the DOCTYPE
    have fin : ∀ s3 : B, s3 = { s1 with h := g3, info := s3.info, ents := entsOf o D.decls, nots := notsOf D.decls, endDt := s3.endDt, finE := s3.finE } → (s3.finE = true → s3.info = [] ∨ o.white = true) → TableOk s3.info D.decls → 
        ∃ u, andThen (run o (events D.after) s3) (setupSubset D.xevs) = Xb.ok u ∧ Made o D s u := by
      intro s3 h3 hfin htab
      have h3h : s3.h = g3 := by rw [h3]
      have K4 : Ok T o s3 dd := by rw [h3]; exact ⟨K3.cur, K3.lt, K3.good, K3.cl, K3.c2, K3.cc, K3.crut, K3.chars, K3.pi, K3.com, K3.cds, K3.cd, K3.nsq, hfin, K3.atts⟩
      have kd : (s3.h.nd dd).kids = l1 ++ [s1.h.top] := by rw [h3h, g3d]; show (g2.nd dd).kids = _; rw [k2, k1]
      have ts : s3.h.top = s1.h.top + 1 := by rw [h3h]; exact tp2
      have fd : lk (s3.h.nd s1.h.top) = lk (dtNode d dd) := by rw [h3h, g3n _ (by omega)]; exact lx2
      obtain ⟨s4, r4, S4⟩ := content_ok hf D.after s3 dd s3.h.top (l1 ++ [s1.h.top]) none okA K4 K4.lt (Nat.le_refl _) ⟨[], by simpa using kd, .nil, fun _ x hx => by
        rw [List.getLast?_append] at hx; simp at hx; subst hx; rw [(lk_f fd).1]; exact (by decide : (10 : Nat) ≠ 3)⟩
      obtain ⟨l2, k4, D4⟩ := S4.kids
      have tp4 := S4.pre.top
      have d3 : s3.doc = dd := by rw [h3]; exact d1
      have d4 : s4.doc = dd := S4.pre.same.doc.trans d3
      have self4 : norm { s4.h.nd dd with kids := [] } = norm { doc0 D with doctype := some s1.h.top } := by
        refine S4.pre.self.trans ?_
        rw [h3h, g3d]
        have := congrArg (fun u : Nd => { u with doctype := some s1.h.top }) (P2.self.trans self1)
        exact this
      have hdd : (s4.h.nd dd).doctype = some s1.h.top := congrArg Nd.doctype self4
      have en := S4.pre.same.ents
      have nd4 : lk (s4.h.nd s1.h.top) = lk (dtNode d dd) := (S4.pre.lk_ _ (by omega) (by omega)).trans fd
      -- the internal subset is written into the DocumentType
      let g := s4.h.upd s1.h.top fun x => { x with sub := D.sub }
      have gn : ∀ y, y ≠ s1.h.top → g.nd y = s4.h.nd y := fun y hy => if_neg hy
      have gd : g.nd s1.h.top = { s4.h.nd s1.h.top with sub := D.sub } := if_pos rfl
      have g5 : ∀ y, (g.nd y).ty = (s4.h.nd y).ty ∧ (g.nd y).kids = (s4.h.nd y).kids ∧ (g.nd y).parent = (s4.h.nd y).parent ∧ (g.nd y).prev = (s4.h.nd y).prev ∧ (g.nd y).next = (s4.h.nd y).next := fun y => by
        by_cases e : y = s1.h.top
        · subst e; rw [gd]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [gn y e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have ty4 : (s4.h.nd s1.h.top).ty = 10 := (lk_f nd4).1
      refine ⟨{ s4 with h := g }, by rw [r4]; exact setup_some hdt (by rw [d4]; exact hdd), by rw [hd0]; exact d4, S4.ok.good.ext (Nat.le_refl _) (fun y _ => g5 y) (fun y hy => ?_), by show s.h.top ≤ s4.h.top; omega, fun y hy yd => ?_, ?_, ?_, ?_, ?_, S4.ok.fin, S4.ok.nsq, l1, l2, some s1.h.top, ?_, ?_, ?_, ?_, ?_⟩
      · have f := g5 y; have a := S4.ok.good.free y hy; have b := S4.ok.good.links_.free y a.1
        exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
      · rw [hT] at hy; rw [hd0] at yd
        show norm (g.nd y) = _
        rw [gn y (by omega)]
        have nk : y ∉ (s3.h.nd dd).kids := by
          rw [kd]; intro hm
          rcases List.mem_append.1 hm with hm | hm
          · have := D1.mem y hm; omega
          · have := List.mem_singleton.1 hm; omega
        exact (S4.pre.far y (by omega) yd nk).trans (by rw [h3h]; exact oldg y hy yd)
      · show s4.ents = _; rw [en.1, h3]
      · show s4.nots = _; rw [en.2.1, h3]
      · show TableOk s4.info _; rw [S4.pre.same.info]; exact htab
      · rw [hT, hd0]
        have A4 := S4.ok.atts; rw [d4] at A4
        exact A4.keep (c := s1.h.top) (Nat.le_refl _) (by rw [ty4]; decide) (by rw [ty4]; decide) (g5 _).1 (fun y _ yc _ => .inl (by rw [gn y yc])) (fun y _ yc => (g5 y).1) fun x x1 x2 _ => absurd (show x < s4.h.top from x2) (by omega)
      · rw [hd0]; show (g.nd dd).kids = _; rw [gn _ (by omega), k4]; simp
      · rw [hd0, hT]; refine D1.frame (Nat.le_refl _) (by show s1.h.top ≤ s4.h.top; omega) fun x x1 x2 => ?_
        show lk (g.nd x) = _
        rw [gn x (by omega), S4.pre.lk_ x (by omega) (by omega), h3h, g3n x (by omega), P2.lk_ x x2 (by omega)]
      · rw [d3] at D4
        rw [hd0, hT]
        show Desc g _ _ s4.h.top l2 (treeOf o s4.info none D.after)
        rw [S4.pre.same.info]
        exact D4.frame (by omega) (Nat.le_refl _) fun x x1 x2 => by rw [gn x (by omega)]
      · rw [hd0]; show norm { g.nd dd with kids := [] } = _
        rw [gn _ (by omega)]; exact self4
      · rw [hdt, hT, hd0]
        refine ⟨by omega, by show s1.h.top < s4.h.top; omega, ?_⟩
        show lk (g.nd s1.h.top) = _
        rw [gd]
        have := congrArg (fun u : Nd => { u with sub := D.sub }) nd4
        exact this
    have fe1 : s1.finE = true → o.white = true := fun h => hw (by rw [← a11]; exact f1.symm.trans h)
    have T0 : TableOk [] [] := fun q => rfl
    cases hs : d.sub with
    | none =>
      have dn' : D.decls = [] := by rw [dn, hs]; rfl
      refine ⟨fun _ => ?_, fun ⟨q, hq⟩ => by rw [dn'] at hq; simp [modelsFor] at hq⟩
      have hb : b = a := by simp only [b, hs]; rfl
      obtain ⟨u, q1, q2⟩ := fin a (by rw [dn', show entsOf o [] = [] by unfold entsOf; split <;> rfl]; show ({ s1 with h := g3 } : B) = _; have h1 := e1.1; have h2 := e1.2.1; simp only [a]; rw [h1, h2]; rfl) (fun h => .inr (fe1 h)) (by rw [dn', show a.info = [] from i1]; exact T0)
      refine ⟨u, ?_, q2⟩
      rw [← q1]; unfold Dc.evs; rw [hdt, start]; unfold Dtd.evs; rw [List.cons_append, es, hb, hs]
      have : on o .endDt a = Xb.ok a := by show (if a.endDt = true then _ else _) = _; rw [if_neg]; rw [show a.endDt = false from e1.2.2.2.2]; simp
      show andThen (run o (.endDt :: events D.after) a) _ = _
      rw [run_cons o _ _ this]
    | some ds =>
      have dn' : D.decls = ds := by rw [dn, hs]; rfl
      have hb : b = { a with com := false, pi := false, endDt := true, ents := [], nots := [] } := by simp only [b, hs]; rfl
      have I : InDt o b := by
        rw [hb]; refine ⟨?_, e1.2.2.1, e1.2.2.2.1, rfl, rfl⟩
        show ((g3.nd s1.doc).doctype).isSome = true; rw [d1, g3d]; rfl
      have T1 : TableOk b.info [] := by rw [hb]; show TableOk s1.info []; rw [i1]; exact T0
      have hrun : run o D.evs st = run o (ds.map Dl.ev ++ (.endDt :: events D.after)) b := by
        unfold Dc.evs; rw [hdt, start]; show run o (Dtd.evs d ++ events D.after) s1 = _; unfold Dtd.evs; rw [List.cons_append, es, hs]; simp
      refine ⟨fun nt => ?_, fun tw => ?_⟩
      · rw [dn'] at nt
        obtain ⟨b1, q1, q2, q3⟩ := decls_ok hf ds [] b I T1 (by simpa using nt)
        rw [List.nil_append] at q3
        have hbf : b1.finE = s1.finE := by rw [q2, hb]
        have q4 : on o .endDt b1 = Xb.ok { b1 with com := o.comments, pi := true, finE := s1.finE || b1.info.isEmpty } := by
          show (if b1.endDt = true then onEndDt o b1 else _) = _
          rw [if_pos (by rw [q2, hb])]; unfold onEndDt
          rw [show b1.com = false by rw [q2, hb], hf, hbf]; simp
        have c1 := S1.ok.com
        have c2 := S1.ok.pi
        have b3 : b.ents = [] ∧ b.nots = [] := by rw [hb]; exact ⟨rfl, rfl⟩
        have q5 : b1.ents = entsOf o ds ∧ b1.nots = notsOf ds := by rw [q2]; exact ⟨by show b.ents ++ _ = _; rw [b3.1]; rfl, by show b.nots ++ _ = _; rw [b3.2]; rfl⟩
        obtain ⟨u, w1, w2⟩ := fin { b1 with com := o.comments, pi := true, finE := s1.finE || b1.info.isEmpty } (by
            rw [dn']
            apply B.ext' <;> first | rfl | exact c1.symm | exact c2.symm | exact q5.1 | exact q5.2 | (show _ = _; dsimp only; rw [q2, hb])) (fun h => by
              have h : (s1.finE || b1.info.isEmpty) = true := h
              rw [Bool.or_eq_true] at h; exact h.elim (fun h => .inr (fe1 h)) fun h => .inl (List.isEmpty_iff.1 h)) (by rw [dn']; exact q3)
        refine ⟨u, ?_, w2⟩
        rw [run_append o _ _ q1, run_cons o _ _ q4] at hrun
        rw [hrun]; exact w1
      · rw [dn'] at tw
        obtain ⟨b1, q1, q2, q3⟩ := decls_twice hf (.endDt :: events D.after) ds [] b I T1 (fun ⟨q, hq⟩ => by simp [modelsFor] at hq) (by simpa using tw)
        refine ⟨b1, by rw [hrun]; exact q1, ?_, ?_, fun y hy yd => by rw [q2, hb]; exact oldg y (hT ▸ hy) (hd0 ▸ yd)⟩
        · rw [q3.1, hb]; exact v1.trans a19
        · rw [q3.2, hb]; exact d1

/-! ### The builder afterwards -/
theorem old_alloc (x : Nd) (h : H) {y : Nat} (hy : y < h.top) : (alloc x h).2.nd y = h.nd y := if_neg (by omega)
theorem reset_eq (o : Opt) (s : B) : reset o s = { s with h := (newDocument s.h).2, doc := s.h.top, cur := some s.h.top, info := [], ents := [], nots := [], cd := false, nsq := if o.ns = true then [] else s.nsq } := by
  unfold reset; split <;> rfl
/-- `reset`, for a builder in any state: a new Document without anything in it, which is the current node; an empty table; no CDATA section. With namespaces the list of declarations that wait is empty too. Nothing else changes: not the parser with its handlers, not `_finish_end_element`, and no node. -/
def ResetLaw (rs : Opt → B → B) (ns0 : B → B) : Prop := (∀ s, (ns0 s).nsq = [] ∧ { ns0 s with nsq := s.nsq } = s) ∧ ∀ (o : Opt) (s : B),
  let t := rs o s
  t.doc = s.h.top ∧ t.cur = some t.doc ∧ t.h.top = s.h.top + 1 ∧ t.h.nd t.doc = { ty := 9, name := cs "#document" } ∧ (∀ y < s.h.top, t.h.nd y = s.h.nd y) ∧ t.info = [] ∧ t.ents = [] ∧ t.nots = [] ∧ t.cd = false ∧
  (o.ns = true → t.nsq = []) ∧ (o.ns = false → t.nsq = s.nsq) ∧
  { t with h := s.h, doc := s.doc, cur := s.cur, info := s.info, ents := s.ents, nots := s.nots, cd := s.cd, nsq := s.nsq } = s
theorem resetLaw_proven : ResetLaw reset initNs := by
  refine ⟨fun s => ⟨rfl, rfl⟩, fun o s => ?_⟩
  dsimp only
  rw [reset_eq]
  exact ⟨rfl, rfl, rfl, if_pos rfl, fun y hy => old_alloc _ _ hy, rfl, rfl, rfl, rfl, fun h => if_pos h, fun h => if_neg (by simp [h]), rfl⟩
/-- A new builder is ready, and so is one after `reset` when it has no parser and no declaration waits; `finish` leaves it so. -/
theorem ready_reset (o : Opt) (s : B) (G : Good s.h) (hq : s.nsq = []) : Ready { reset o s with live := false } := by
  rw [reset_eq]
  exact ⟨rfl, if_pos rfl, Nat.lt_succ_self _, G.alloc _ rfl ⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl, by show (if o.ns = true then [] else s.nsq) = []; rw [hq, ite_self]⟩
/-- `ExpatBuilder(options)`: a builder that is ready, with one new Document; `_finish_end_element` is the method. -/
def NewLaw (n : Opt → H → B) : Prop := ∀ (o : Opt) (h : H), Good h → Ready (n o h) ∧ (n o h).doc = h.top ∧ (n o h).h.top = h.top + 1 ∧ (∀ y < h.top, (n o h).h.nd y = h.nd y) ∧ (n o h).finE = false
theorem newLaw_proven : NewLaw new := by
  intro o h G
  have R := ready_reset o { h := h, doc := 0, cur := none } G rfl
  have e : ({ reset o { h := h, doc := 0, cur := none } with live := false } : B) = new o h := by unfold new; rw [reset_eq]
  rw [e] at R
  refine ⟨R, ?_⟩
  unfold new; rw [reset_eq]
  exact ⟨rfl, rfl, fun y hy => old_alloc _ _ hy, rfl⟩

/-! ### `_finish_end_element` is `id` from an earlier parse -/
theorem andThen_fin {r : S} {f : B → S} (h : r.2.finE = true) (hf : ∀ s, s.finE = true → (f s).2.finE = true) : (andThen r f).2.finE = true := by
  obtain ⟨a, s⟩ := r; cases a with | error e => exact h | ok u => exact hf s h
theorem put_fin (n : Nat) (s : B) : (put n s).2.finE = s.finE := by unfold put; cases s.cur <;> rfl
theorem judge_fin {o : Opt} (hf : o.flt = none) (n : Nat) (s : B) : (judge o n s).2.finE = s.finE := by unfold judge; rw [hf]; rfl
theorem text_fin (d : T) (s : B) : (text d s).2.finE = s.finE := by unfold text; exact put_fin _ _
theorem onText_fin (d : T) (s : B) : (onText d s).2.finE = s.finE := by unfold onText; split; split; rfl; exact text_fin _ _; exact text_fin _ _
theorem onTextC_fin (d : T) (s : B) : (onTextC d s).2.finE = s.finE := by
  unfold onTextC; dsimp only; split
  · split
    · split
      · rfl
      · split
        · rfl
        · exact put_fin _ _
    · exact put_fin _ _
  · exact onText_fin _ _
def Opt.wh (o : Opt) : Opt := { o with white := true }
theorem finEnd_fin (o : Opt) (e : Nat) {s : B} (h : s.finE = true) : finEnd o e s = Xb.ok s := by unfold finEnd; rw [if_pos h]
/-- Then `whitespace_in_element_content` is not looked at any more, and it stays so. -/
theorem on_fin {o : Opt} (hf : o.flt = none) (e : Ev) {s : B} (h : s.finE = true) : on o.wh e s = on o e s ∧ (on o e s).2.finE = true := by
  have elN_ : ∀ n l (s : B), s.finE = true → (elN n l s).2.finE = true := fun n l s h => by
    unfold elN; split
    · exact h
    · dsimp only
      refine andThen_fin ((put_fin _ _).trans h) fun s h => andThen_fin h fun s h => ?_
      split <;> exact h
  have el0_ : ∀ n l (s : B), s.finE = true → (el0 o n l s).2.finE = true := fun n l s h => by
    unfold el0; dsimp only
    refine andThen_fin ((put_fin _ _).trans h) fun s h => andThen_fin h fun s h => ?_
    split
    · exact h
    · unfold finStart; rw [hf]; exact h
  have base : ∀ n l (s : B), s.finE = true → elBase o.wh n l s = elBase o n l s ∧ (elBase o n l s).2.finE = true := fun n l s h => by
    refine ⟨rfl, ?_⟩
    unfold elBase; dsimp only
    have h1 : (if s.first = true then { s with first := false, finE := s.finE || (o.flt.isNone && s.info.isEmpty) } else s).finE = true := by split; exact (by simp [h]); exact h
    split
    · exact elN_ _ _ _ h1
    · exact el0_ _ _ _ h1
  cases e with
  | start n l =>
    show onStart o.wh n l s.crut s = onStart o n l s.crut s ∧ (onStart o n l s.crut s).2.finE = true
    generalize s.crut = cr
    induction cr generalizing s with
    | nil => unfold onStart; exact base _ _ _ h
    | cons x r ih =>
      obtain ⟨b, k⟩ := x
      cases b with
      | false => exact ⟨rfl, h⟩
      | true => unfold onStart; dsimp only; rw [(ih h).1]; exact ⟨rfl, andThen_fin (ih h).2 fun s h => h⟩
  | stop n =>
    show onStop o.wh n s.crut s = onStop o n s.crut s ∧ (onStop o n s.crut s).2.finE = true
    generalize s.crut = cr
    induction cr generalizing s with
    | nil =>
      unfold onStop stopBase; dsimp only
      cases hc : s.cur with
      | none => exact ⟨rfl, h⟩
      | some e =>
        dsimp only
        rw [finEnd_fin _ e (s := { s with crut := [], cur := (s.h.nd e).parent }) h, finEnd_fin _ e (s := { s with crut := [], cur := (s.h.nd e).parent }) h]
        refine ⟨rfl, ?_⟩
        repeat' split
        all_goals exact h
    | cons x r ih =>
      obtain ⟨b, k⟩ := x
      cases b with
      | false => cases k <;> exact ⟨rfl, h⟩
      | true =>
        cases k with
        | zero => exact ⟨rfl, h⟩
        | succ k => unfold onStop; rw [(ih h).1]; exact ⟨rfl, andThen_fin (ih h).2 fun s h => h⟩
  | xmlDecl => exact ⟨rfl, h⟩
  | startDt n y p b =>
    refine ⟨rfl, ?_⟩
    show (onStartDt o n y p b s).2.finE = true
    unfold onStartDt; rw [hf]; dsimp only
    refine andThen_fin h fun s h => ?_
    split <;> exact h
  | endDt => refine ⟨rfl, ?_⟩; show (if s.endDt = true then onEndDt o s else _).2.finE = true; split; (show (s.finE || _) = true; rw [h]; rfl); exact h
  | entity n b v y p t =>
    refine ⟨rfl, ?_⟩
    show (if s.ent = true then onEntity o _ b s else _).2.finE = true
    unfold onEntity; rw [hf]; repeat' split
    all_goals exact h
  | «notation» n y p =>
    refine ⟨rfl, ?_⟩
    show (if s.nota = true then onNotation o _ s else _).2.finE = true
    unfold onNotation; rw [hf]; repeat' split
    all_goals exact h
  | elDecl n t => refine ⟨rfl, ?_⟩; show (onElDecl n t s).2.finE = true; unfold onElDecl; repeat' split
                  all_goals exact h
  | attDecl => exact ⟨rfl, h⟩
  | nsDecl p u => refine ⟨rfl, ?_⟩; show (if _ then _ else _ : S).2.finE = true; split <;> exact h
  | text d =>
    refine ⟨rfl, ?_⟩; show (if s.chars = true then (if o.cdata = true then onTextC d s else onText d s) else Xb.ok s).2.finE = true
    split
    · split
      · exact (onTextC_fin _ _).trans h
      · exact (onText_fin _ _).trans h
    · exact h
  | cdOn => refine ⟨rfl, ?_⟩; show (if _ then _ else _ : S).2.finE = true; split <;> exact h
  | cdOff => refine ⟨rfl, ?_⟩; show (if _ then _ else _ : S).2.finE = true; split <;> exact h
  | com d => exact ⟨rfl, (com_fin hf d s).trans h⟩
  | pi t d => exact ⟨rfl, (pi_fin hf t d s).trans h⟩
  | bad e => exact ⟨rfl, h⟩
theorem run_fin {o : Opt} (hf : o.flt = none) : ∀ (l : List Ev) {s : B}, s.finE = true → run o.wh l s = run o l s ∧ (run o l s).2.finE = true
  | [], s, h => ⟨rfl, h⟩
  | e :: l, s, h => by
    obtain ⟨h1, h2⟩ := on_fin hf e h
    rw [run, run, h1]
    generalize on o e s = x at h2
    obtain ⟨a, t⟩ := x
    cases a with
    | error e => exact ⟨rfl, h2⟩
    | ok u => exact run_fin hf l h2
theorem setup_fin (xs : List XEv) (s : B) : (setupSubset xs s).2.finE = s.finE := by
  unfold setupSubset
  split
  · rfl
  · split <;> rfl

/-! ### parseString -/
theorem finish_built {o p : Opt} {D : Dc} {s u : B} (M : Made p D s u) (lt : s.doc < s.h.top) (hs : s.finE = true → u.finE = true) (hw : p.white = true → o.white = false → s.finE = true) :
    ∃ r t, finish o u = (.ok r, t) ∧ DocBuilt p D s t r ∧ Ready t ∧ (s.finE = true → t.finE = true) ∧ (o.white = false → t.finE = true → s.finE = true ∨ r.info = []) := by
  refine ⟨_, _, rfl, ?_⟩
  have R := ready_reset o u M.good M.nsq
  have e : ({ reset o u with live := false } : B) = { u with h := (newDocument u.h).2, doc := u.h.top, cur := some u.h.top, info := [], ents := [], nots := [], cd := false, nsq := if o.ns = true then [] else u.nsq, live := false } := by rw [reset_eq]
  rw [e] at R ⊢
  have tp := M.top
  have od : ∀ y < u.h.top, (newDocument u.h).2.nd y = u.h.nd y := fun y hy => old_alloc _ _ hy
  have nd : (newDocument u.h).2.nd u.h.top = { ty := 9, name := cs "#document" } := if_pos rfl
  obtain ⟨l1, l2, dn, t1, t2, t3, t4, t5⟩ := M.tree
  refine ⟨⟨M.doc, R.good, ⟨tp, Nat.lt_succ_self _⟩, fun y hy yd => ?_, M.ents, M.nots, M.info, fun x x1 x2 x3 => ?_, l1, l2, dn, ?_, ?_, ?_, ?_, ?_⟩, R, hs, fun h1 h2 => ?_⟩
  · show norm ((newDocument u.h).2.nd y) = _; rw [od y (by omega)]; exact M.old y hy yd
  · have x2 : x < u.h.top + 1 := x2
    have x3 : ((newDocument u.h).2.nd x).ty = 2 := x3
    have x4 : x < u.h.top := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 x2 with h | h
      · exact h
      · subst h; rw [nd] at x3; cases x3
    rw [od x x4] at x3
    obtain ⟨a1, ⟨t, q1, q2, q3, q4⟩, a3⟩ := M.atts x x1 x4 x3
    exact ⟨by show ((newDocument u.h).2.nd x).doc = _; rw [od x x4]; exact a1, ⟨t, by show ((newDocument u.h).2.nd x).kids = _ ∧ x < t ∧ t < u.h.top + 1 ∧ ((newDocument u.h).2.nd t).ty = 3 ∧ ((newDocument u.h).2.nd t).name = _ ∧ ((newDocument u.h).2.nd t).data = ((newDocument u.h).2.nd x).data ∧ ((newDocument u.h).2.nd t).nul = ((newDocument u.h).2.nd x).nul ∧ ((newDocument u.h).2.nd t).parent = none; rw [od x x4, od t q3]; exact ⟨q1, q2, by omega, q4⟩⟩, by show ((newDocument u.h).2.nd x).nul = true ↔ ((newDocument u.h).2.nd x).ns = _ ∧ ((newDocument u.h).2.nd x).data = _; rw [od x x4]; exact a3⟩
  · show ((newDocument u.h).2.nd s.doc).kids = _; rw [od _ (by omega)]; exact t1
  · exact t2.frame (Nat.le_refl _) (Nat.le_refl _) fun x _ x2 => by show lk ((newDocument u.h).2.nd x) = _; rw [od x x2]
  · exact t3.frame (Nat.le_refl _) (Nat.le_refl _) fun x _ x2 => by show lk ((newDocument u.h).2.nd x) = _; rw [od x x2]
  · show norm { (newDocument u.h).2.nd s.doc with kids := [] } = _; rw [od _ (by omega)]; exact t4
  · cases hd : D.dt <;> cases dn <;> rw [hd] at t5
    · trivial
    · exact t5.elim
    · exact t5.elim
    · refine ⟨t5.1, t5.2.1, ?_⟩; show lk ((newDocument u.h).2.nd _) = _; rw [od _ t5.2.1]; exact t5.2.2
  · rcases M.fin h2 with h | h
    · exact .inr h
    · exact .inl (hw h h1)
theorem docLaw_proven : DocLaw parseString := by
  intro o D s hf R m0 okA
  have key : ∀ p : Opt, p.flt = none → p.ns = o.ns → CtOk p D.after → (s.finE = true → p.white = true) → (p.white = true → o.white = false → s.finE = true) → (run p D.evs (getParser p s) = run o D.evs (getParser o s)) →
      (s.finE = true → (run o D.evs (getParser o s)).2.finE = true) →
      (¬Twice D.decls → ∃ r t, parseString o D.evs D.xevs s = (.ok r, t) ∧ DocBuilt p D s t r ∧ Closed o s t r) ∧
      (Twice D.decls → ∃ t, parseString o D.evs D.xevs s = (.error ⟨"AssertionError", []⟩, t) ∧ t.live = true ∧ t.doc = s.doc ∧ ∀ y < s.h.top, y ≠ s.doc → norm (t.h.nd y) = norm (s.h.nd y)) := by
    intro p h1 _ h3 h4 h5 h6 h7
    obtain ⟨C1, C2⟩ := docCore p D s h1 R m0 h3 h4
    rw [h6] at C1 C2
    refine ⟨fun nt => ?_, fun tw => ?_⟩
    · obtain ⟨u, e, M⟩ := C1 nt
      have hs : s.finE = true → u.finE = true := fun h => by
        have := andThen_fin (f := setupSubset D.xevs) (h7 h) fun s h => (setup_fin _ s).trans h
        rw [e] at this; exact this
      obtain ⟨r, t, q1, q2, q3, q4, q5⟩ := finish_built (o := o) M R.lt hs h5
      exact ⟨r, t, by unfold parseString; rw [e]; exact q1, q2, q3, q4, q5⟩
    · obtain ⟨u, e, h⟩ := C2 tw
      refine ⟨u, ?_, h⟩
      unfold parseString; rw [e]; dsimp only [andThen, fail]; rw [if_neg (by decide)]; rfl
  unfold Opt.used
  by_cases hs : s.finE = true
  · rw [if_pos hs]
    have hg : (getParser o s).finE = true := by unfold getParser install; split <;> exact hs
    have r1 := run_fin hf D.evs hg
    refine key o.wh hf rfl ?_ (fun _ => rfl) (fun _ _ => hs) r1.1 fun _ => r1.2
    have : ∀ t : Ct, CtOk o t → CtOk o.wh t := fun t => by
      induction t with
      | nil => exact id
      | el n ds as k r ik ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ik h.2.2.2.2.2.2.2.1, ih h.2.2.2.2.2.2.2.2⟩
      | text _ _ ih => exact ih
      | cdata _ _ ih => exact ih
      | com _ _ ih => exact ih
      | pi _ _ _ ih => exact ih
    exact this _ okA
  · rw [if_neg hs]
    exact key o hf rfl okA (fun h => absurd h hs) (fun h1 h2 => by rw [h1] at h2; cases h2) rfl fun h => absurd h hs

/-! ### A parse that is stopped -/
/-- A new builder state after s, as `doc = self.document; self.reset(); self._parser = None` leaves it -/
structure Let (s t : B) : Prop where
  live : t.live = false
  doc : t.doc = s.h.top ∧ t.cur = some t.doc ∧ t.h.nd t.doc = { ty := 9, name := cs "#document" } ∧ t.h.top = s.h.top + 1
  old : ∀ y < s.h.top, t.h.nd y = s.h.nd y
  info : t.info = [] ∧ t.ents = [] ∧ t.nots = [] ∧ t.cd = false
  finE : t.finE = s.finE
/-- parseString of any builder with any options and any filter, when the calls `a` go well and the next one, e, raises x. A ParseEscape (the filter answered FILTER_INTERRUPT): the result is the document as it is then, with no internal subset, and the builder is as after any parse. Anything else, an ExpatError or what a filter raises, goes on, and the builder stays as it is, with its parser and the unfinished document. The calls b that would come, and the extractor, do not matter. -/
def StopLaw (p : Opt → List Ev → List XEv → B → Except E Got × B) : Prop := ∀ (o : Opt) (a b : List Ev) (e : Ev) (xs : List XEv) (s s1 s2 : B) (x : E), run o a (getParser o s) = Xb.ok s1 → on o e s1 = fail x s2 →
  (x = escape → ∃ t, p o (a ++ e :: b) xs s = (.ok ⟨s2.doc, s2.info, s2.ents, s2.nots⟩, t) ∧ Let s2 t) ∧ (x ≠ escape → p o (a ++ e :: b) xs s = (.error x, s2))
theorem stopLaw_proven : StopLaw parseString := by
  intro o a b e xs s s1 s2 x h1 h2
  have hr : run o (a ++ e :: b) (getParser o s) = fail x s2 := by rw [run_append o _ _ h1, run, h2]; rfl
  unfold parseString; rw [hr]; dsimp only [andThen, fail]
  refine ⟨fun h => ?_, fun h => by rw [if_neg h]⟩
  rw [if_pos h]
  refine ⟨_, rfl, ?_⟩
  rw [reset_eq]
  exact ⟨rfl, ⟨rfl, rfl, if_pos rfl, rfl⟩, fun y hy => old_alloc _ _ hy, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
end PyLean.TextLibs.Dom.Xb
