import PyLean.TextLibs.EtC.Module
import PyLean.TextLibs.EtC.ParserWrong

/-! The laws of `Module.lean` -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω α β : Type}

/-- The state that this module object holds, whichever other modules were made from the same definition; NULL before the module has one. -/
def StateOfLaw (f : Obj → SM ω → Option Obj) : Prop := ∀ m s, (∀ t st, s.w.mods m = some ⟨t, some st⟩ → f m s = some m) ∧ (∀ t, s.w.mods m = some ⟨t, none⟩ → f m s = none)
/-- The state of the module that the class itself was made for; its bases are not looked at. A class that was made without a module, as each class of a Python program is, has none. -/
def StateByClsLaw (f : GIO ω → Obj → SM ω → Option Obj) : Prop := ∀ E cls s, (∀ m t st, E.isHeap cls = true → E.moduleOf cls = some m → s.w.mods m = some ⟨t, some st⟩ → f E cls s = some m) ∧
  (∀ m t, E.isHeap cls = true → E.moduleOf cls = some m → s.w.mods m = some ⟨t, none⟩ → f E cls s = none) ∧ (E.isHeap cls = true → E.moduleOf cls = none → f E cls s = none) ∧ (E.isHeap cls = false → f E cls s = none)
/-- A class that was made for a module of `_elementtree` -/
def Ours (E : GIO ω) (s : SM ω) (c m : Obj) : Prop := E.isHeap c = true ∧ E.moduleOf c = some m ∧ ∃ st, s.w.mods m = some ⟨E.theDef, st⟩
/-- The first class in the mro of the type that was made for a module of `_elementtree`, the type itself included, gives its module; so a class of a Python program uses the state of the module of its base, and of the first of them if there are bases of two such modules. NULL if there is none, or if that module has no state. A type that is no heap type has no heap type in its mro. -/
def StateByTypeLaw (f : GIO ω → Obj → SM ω → Option Obj) : Prop := ∀ E tp s, (∃ l, E.mro tp = tp :: l) → (E.isHeap tp = false → ∀ c ∈ E.mro tp, E.isHeap c = false) →
  (∀ before c behind m, E.mro tp = before ++ c :: behind → (∀ x ∈ before, ∀ k, ¬Ours E s x k) → Ours E s c m → (∀ st, s.w.mods m = some ⟨E.theDef, some st⟩ → f E tp s = some m) ∧ (s.w.mods m = some ⟨E.theDef, none⟩ → f E tp s = none)) ∧
  ((∀ c ∈ E.mro tp, ∀ k, ¬Ours E s c k) → f E tp s = none)

/-- A field of the state gets what the call gives, and k follows. When the call fails, the field is NULL and its exception is the outcome. -/
def Sets (m : Obj) (call : M (MW ω) α) (put : Option α → MState → MState) (s : SM ω) (z : Except Exc β × SM ω) (k : α → SM ω → Prop) : Prop :=
  (∀ e s', call s = (.error e, s') → z = (.error e, setM s' m (put none))) ∧ ∀ x s', call s = (.ok x, s') → k x (setM s' m (put (some x)))
/-- A type is made only if its field is still NULL. -/
def Creates (E : GIO ω) (m : Obj) (field : MState → Option Obj) (put : Option Obj → MState → MState) (spec : Spec) (name : String) (s : SM ω) (z : Except Exc β × SM ω) (k : SM ω → Prop) : Prop :=
  (field (mst s m) ≠ none → k s) ∧ (field (mst s m) = none → Sets m (E.newType m name spec none) put s z fun _ s => k s)
/-- What the module gets under the name of a type -/
def Publishes (E : GIO ω) (m type : Obj) (s : SM ω) (z : Except Exc β × SM ω) (k : SM ω → Prop) : Prop :=
  Then (E.ready type) s z fun _ s => Then (E.setItem m (E.typeName type) type) s z fun _ s => k s
/-- `module_exec(m)`. In this order, and the first exception ends it and leaves in the state and in the dict of the module what was set before: the four types; `copy.deepcopy`; the module `xml.etree.ElementPath`; `pyexpat.expat_CAPI`, and what it points to if it is a capsule of this name; ImportError if the magic, up to its first NUL, or one of the three numbers of the version is another one, or if the struct is smaller; eight strings; then the class ParseError, which goes into the state and into the dict, and the three types Element, TreeBuilder and XMLParser go into the dict under their names. The iterator is not in the dict. The factories are not touched. -/
def ModuleExecLaw (f : GIO ω → Obj → M (MW ω) Unit) : Prop := ∀ E m s, let z := f E m s
  Creates E m (·.elementIter) (fun x t => { t with elementIter := x }) .elementIter "_elementtree._element_iterator" s z fun s =>
  Creates E m (·.treeBuilder) (fun x t => { t with treeBuilder := x }) .treeBuilder "xml.etree.ElementTree.TreeBuilder" s z fun s =>
  Creates E m (·.element) (fun x t => { t with element := x }) .element "xml.etree.ElementTree.Element" s z fun s =>
  Creates E m (·.xmlParser) (fun x t => { t with xmlParser := x }) .xmlParser "xml.etree.ElementTree.XMLParser" s z fun s =>
  Sets m (E.importAttr "copy" "deepcopy") (fun x t => { t with deepcopy := x }) s z fun _ s =>
  Sets m (E.importModule "xml.etree.ElementPath") (fun x t => { t with elementPath := x }) s z fun _ s =>
  Sets m (E.importAttr "pyexpat" "expat_CAPI") (fun x t => { t with capsule := x }) s z fun _ s =>
  ∀ y, (mst s m).capsule.getD 0 = y → Sets m (E.pointer y "pyexpat.expat_CAPI") (fun x t => { t with capi := x }) s z fun c s =>
  let Good := cstr c.magic = ("pyexpat.expat_CAPI 1.1".toList.map Char.toNat) ∧ E.sizeofCapi ≤ c.size ∧ c.version = E.version
  (¬Good → z = (.error (.py (.named "ImportError" "pyexpat version is incompatible")), s)) ∧ (Good →
  Sets m (E.intern "append") (fun x t => { t with sAppend := x }) s z fun _ s =>
  Sets m (E.intern "find") (fun x t => { t with sFind := x }) s z fun _ s =>
  Sets m (E.intern "findall") (fun x t => { t with sFindall := x }) s z fun _ s =>
  Sets m (E.intern "findtext") (fun x t => { t with sFindtext := x }) s z fun _ s =>
  Sets m (E.intern "iterfind") (fun x t => { t with sIterfind := x }) s z fun _ s =>
  Sets m (E.intern "tail") (fun x t => { t with sTail := x }) s z fun _ s =>
  Sets m (E.intern "text") (fun x t => { t with sText := x }) s z fun _ s =>
  Sets m (E.intern "doctype") (fun x t => { t with sDoctype := x }) s z fun _ s =>
  (∀ e s', E.newException "xml.etree.ElementTree.ParseError" (some (E.exc "SyntaxError")) none s = (.error e, s') → z = (.error e, setM s' m fun t => { t with parseError := none })) ∧
  ∀ x s', E.newException "xml.etree.ElementTree.ParseError" (some (E.exc "SyntaxError")) none s = (.ok x, s') → let s := setM s' m fun t => { t with parseError := some x }
  Then (E.setItem m "ParseError" x) s z fun _ s =>
  ∀ a b c, (mst s m).element.getD 0 = a → (mst s m).treeBuilder.getD 0 = b → (mst s m).xmlParser.getD 0 = c →
    Publishes E m a s z fun s => Publishes E m b s z fun s => Publishes E m c s z fun s => z = (.ok (), s))
/-- The import of the shared library calls this once for each import: the answer is always the one definition, no module: the name `_elementtree`, two functions, a state for each module, one function that runs for each new module, which is `module_exec`, and the promises that it can be used with a GIL for each interpreter and without a GIL. The definition gets its index at the first call only. No exception. -/
def PyInitLaw (f : GIO ω → M (MW ω) (Obj × Def ω)) : Prop := ∀ E s, ∃ d s', f E s = (.ok (E.theDef, d), s') ∧
  d.name = "_elementtree" ∧ d.methods = ["SubElement", "_set_factories"] ∧ d.hasState = true ∧ (∃ g : GIO ω → Obj → M (MW ω) Unit, d.slots = [.abi, .exec (g E), .perInterpreterGil, .gilNotUsed] ∧ ModuleExecLaw g) ∧
  (s.w.index E.theDef ≠ 0 → s' = s) ∧ (s.w.index E.theDef = 0 → s' = { s with w := { s.w with index := fun x => if x = E.theDef then s.w.nextIndex else s.w.index x, nextIndex := s.w.nextIndex + 1 } })
/-- A field becomes NULL first; then its object loses a reference, which can run code. -/
def Lets (D : DIO ω) (op : Obj) (x : Option Obj) (clear : DElem → DElem) (s s' : DS ω) : Prop := (x = none → s' = s) ∧ ∀ y, x = some y → s' = D.decref y (s.put op clear)
/-- The end of an element. First the garbage collector forgets it; then its weak references die and their callbacks run, while the element is still whole; only then tag, text, tail, the dict of the attributes and the children, from the first to the last, each lose a reference; last the memory goes back and the type loses its reference. -/
def ElementDeallocLaw (f : DIO ω → Obj → DS ω → DS ω) : Prop := ∀ D op s, let s1 := D.untrack op s
  ∀ s2, ((s1.get op).weak = true → s2 = D.clearWeakRefs op s1) → ((s1.get op).weak = false → s2 = s1) →
  ∀ s3, Lets D op (s2.get op).tag (fun e => { e with tag := none }) s2 s3 → ∀ s4, Lets D op ((s3.get op).text.map (·.obj)) (fun e => { e with text := none }) s3 s4 →
  ∀ s5, Lets D op ((s4.get op).tail.map (·.obj)) (fun e => { e with tail := none }) s4 s5 →
  ∀ s6, ((s5.get op).extra = none → s6 = s5) →
    (∀ a children, (s5.get op).extra = some (a, children) → ∀ t, (a = none → t = s5.put op fun e => { e with extra := none }) → (∀ d, a = some d → t = D.decref d (s5.put op fun e => { e with extra := none })) → s6 = children.foldl (fun s c => D.decref c s) t) →
  f D op s = D.decref (D.typeOf op) { s6 with el := fun x => if x = op then none else s6.el x }

/-! Proofs -/
theorem stateOf_law : StateOfLaw (ω := ω) stateOf := fun m s => ⟨fun t st h => by simp [stateOf, h], fun t h => by simp [stateOf, h]⟩
theorem stateByCls_law : StateByClsLaw (ω := ω) stateByCls := fun E c s => ⟨fun m t st a b h => by simp [stateByCls, a, b, h], fun m t a b h => by simp [stateByCls, a, b, h], fun a b => by simp [stateByCls, a, b], fun a => by simp [stateByCls, a]⟩
theorem ours_iff {E : GIO ω} {s : SM ω} {c m : Obj} : Ours E s c m ↔ E.isHeap c = true ∧ (E.moduleOf c).filter (hasToken E.theDef s) = some m := by
  simp only [Ours, Option.filter_eq_some_iff, hasToken]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases s.w.mods m with _ | ⟨t, st⟩
  · simp
  · simp
/-- The search over the whole mro -/
def seek (E : GIO ω) (s : SM ω) : List Obj → Option Obj
  | [] => none
  | c :: l => if E.isHeap c = false then seek E s l else match (E.moduleOf c).filter (hasToken E.theDef s) with
    | some m => some m
    | none => seek E s l
theorem loop_seek {E : GIO ω} {s : SM ω} : ∀ l, moduleByDef.loop E E.theDef s l = seek E s l
  | [] => rfl
  | c :: l => by simp only [moduleByDef.loop, seek, loop_seek l]; rfl
theorem seek_skip {E : GIO ω} {s : SM ω} : ∀ (a l : List Obj), (∀ x ∈ a, ∀ k, ¬Ours E s x k) → seek E s (a ++ l) = seek E s l
  | [], _, _ => rfl
  | x :: a, l, h => by
    have ih := seek_skip a l fun y m => h y (by simp [m])
    have h := h x (by simp)
    simp only [ours_iff, not_and] at h
    cases c : E.isHeap x with
    | false => simp only [List.cons_append, seek, c, if_true, ih]
    | true =>
      cases d : (E.moduleOf x).filter (hasToken E.theDef s) with
      | none => simp only [List.cons_append, seek, c, Bool.true_eq_false, if_false, d, ih]
      | some m => exact absurd d (h m c)
theorem byDef_seek {E : GIO ω} {tp : Obj} {s : SM ω} (h : ∃ l, E.mro tp = tp :: l) (g : E.isHeap tp = false → ∀ c ∈ E.mro tp, E.isHeap c = false) : moduleByDef E tp E.theDef s = seek E s (E.mro tp) := by
  obtain ⟨l, h⟩ := h
  cases c : E.isHeap tp with
  | false =>
    have := seek_skip (E := E) (s := s) (E.mro tp) [] fun x m k o => by have := g c x m; simp [Ours, this] at o
    rw [List.append_nil] at this
    rw [this]; simp [moduleByDef, c, seek]
  | true => simp only [moduleByDef, c, Bool.true_eq_false, if_false, h, seek, List.tail_cons, loop_seek]; rfl
theorem stateByType_law : StateByTypeLaw (ω := ω) stateByType := by
  intro E tp s h g
  refine ⟨fun a c b m e ha hc => ?_, fun ha => ?_⟩
  · have k : moduleByDef E tp E.theDef s = some m := by
      rw [byDef_seek h g, e, seek_skip a _ ha, seek, (ours_iff.1 hc).2, if_neg (by simp [hc.1])]
    refine ⟨fun st q => ?_, fun q => ?_⟩
    · simp only [stateByType, k]; exact (stateOf_law m s).1 _ st q
    · simp only [stateByType, k]; exact (stateOf_law m s).2 _ q
  · have := seek_skip (E := E) (s := s) (E.mro tp) [] ha
    rw [List.append_nil] at this
    simp only [stateByType, byDef_seek h g, this, seek]
theorem sets_iff {m : Obj} {call : M (MW ω) α} {put : Option α → MState → MState} {s : SM ω} {z : Except Exc β × SM ω} {P : α → SM ω → Prop} : Sets m call put s z P ↔ Then (store m call put) s z P := by
  unfold Sets Then store
  rcases call s with ⟨e | x, s'⟩
  · exact ⟨fun h => h.1 e s' rfl, fun h => ⟨fun _ _ q => by cases q; exact h, fun _ _ q => by cases q⟩⟩
  · exact ⟨fun h => h.2 x s' rfl, fun h => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact h⟩⟩
theorem fill_bind {m : Obj} {call : M (MW ω) α} {put : Option α → MState → MState} {k : Unit → M (MW ω) β} {s : SM ω} : (fill m call put >>= k) s = (store m call put >>= fun _ => k ()) s := by
  simp only [fill, bind_run]; rcases store m call put s with ⟨_ | _, _⟩ <;> rfl
theorem fill_then {m : Obj} {call : M (MW ω) α} {put : Option α → MState → MState} {k : Unit → M (MW ω) β} {s : SM ω} {z : Except Exc β × SM ω} {P : α → SM ω → Prop} (h : z = (fill m call put >>= k) s) (H : ∀ x s', z = k () s' → P x s') : Sets m call put s z P :=
  sets_iff.2 (then_of (k := fun _ => k ()) (h.trans fill_bind) H)
theorem create_then {E : GIO ω} {m : Obj} {field : MState → Option Obj} {put : Option Obj → MState → MState} {spec : Spec} {k : Unit → M (MW ω) β} {s : SM ω} {z : Except Exc β × SM ω} {P : SM ω → Prop} (h : z = (createType E m field put spec >>= k) s) (H : ∀ s', z = k () s' → P s') : Creates E m field put spec spec.name s z P := by
  refine ⟨fun g => H s ?_, fun g => ?_⟩
  · rw [h]; simp only [createType, bind_run, now_run, ite_run, Option.isSome_iff_ne_none.2 g, if_true, pure_run]
  · refine fill_then (k := k) (put := put) ?_ fun x s' h => H _ h
    rw [h]; simp only [createType, bind_run, now_run, ite_run, g, Option.isSome_none, Bool.false_eq_true, if_false]
theorem publish_then {E : GIO ω} {m t : Obj} {l : List Obj} {s : SM ω} {z : Except Exc Unit × SM ω} {P : SM ω → Prop} (h : z = addTypes E m (t :: l) s) (H : ∀ s', z = addTypes E m l s' → P s') : Publishes E m t s z P := by
  refine then_of (m := E.ready t) (k := fun _ => E.setItem m (E.typeName t) t >>= fun _ => addTypes E m l) (h.trans ?_) fun _ s' h => then_of h fun _ s' h => H s' h
  simp only [addTypes, addType, bind_run]; rcases E.ready t s with ⟨_ | _, _⟩ <;> rfl
theorem usable_iff {E : GIO ω} {c : Capi} : usable E c = true ↔ cstr c.magic = ("pyexpat.expat_CAPI 1.1".toList.map Char.toNat) ∧ E.sizeofCapi ≤ c.size ∧ c.version = E.version := by
  rcases c with ⟨a, b, c1, c2, c3⟩
  rcases h : E.version with ⟨v1, v2, v3⟩
  simp only [usable, h, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, Prod.mk.injEq, and_assoc, ascii]
theorem moduleExec_law : ModuleExecLaw (ω := ω) moduleExec := by
  intro E m s z
  refine create_then rfl fun s h => create_then h fun s h => create_then h fun s h => create_then h fun s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => ?_
  intro y e
  subst e
  rw [bind_run, now_run] at h
  refine sets_iff.2 (then_of h fun c s h => ?_)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [h, if_pos (by cases q : usable E c with | false => rfl | true => exact absurd (usable_iff.1 q) g)]; rfl
  rw [if_neg (by rw [usable_iff.2 g]; decide)] at h
  refine fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => fill_then h fun x s h => ⟨fun e s' g => ?_, fun x s' g => ?_⟩
  · rw [h]; simp only [bind_run, trying, g, modify_run, addObject, err_run, Except.toOption]
  · have h : z = (E.setItem m "ParseError" x >>= fun _ => now (fun s => mst s m) >>= fun t => addTypes E m [t.element.getD 0, t.treeBuilder.getD 0, t.xmlParser.getD 0]) (setM s' m fun t => { t with parseError := some x }) := by
      rw [h]; simp only [bind_run, trying, g, modify_run, addObject, Except.toOption]
    refine then_of h fun _ s h a b c e1 e2 e3 => ?_
    subst e1 e2 e3
    rw [bind_run, now_run] at h
    exact publish_then h fun s h => publish_then h fun s h => publish_then h fun s h => h
theorem pyInit_law : PyInitLaw (ω := ω) pyInit := by
  intro E s
  refine ⟨theModule E, _, rfl, rfl, rfl, rfl, ⟨moduleExec, rfl, moduleExec_law⟩, fun h => if_neg h, fun h => if_pos h⟩
theorem elementDealloc_law : ElementDeallocLaw (ω := ω) elementDealloc := by
  intro D op s s1 s2 a b s3 h3 s4 h4 s5 h5 s6 c d
  have e2 : s2 = if (s1.get op).weak = true then D.clearWeakRefs op s1 else s1 := by
    cases q : (s1.get op).weak with
    | true => rw [if_pos rfl]; exact a q
    | false => rw [if_neg (by decide)]; exact b q
  have e3 : s3 = match (s2.get op).tag with | some y => D.decref y (s2.put op fun e => { e with tag := none }) | none => s2 := by rcases q : (s2.get op).tag with _ | y <;> (rw [q] at h3; first | exact h3.1 rfl | exact h3.2 _ rfl)
  have e4 : s4 = match (s3.get op).text with | some y => D.decref y.obj (s3.put op fun e => { e with text := none }) | none => s3 := by rcases q : (s3.get op).text with _ | y <;> (rw [q] at h4; first | exact h4.1 rfl | exact h4.2 _ rfl)
  have e5 : s5 = match (s4.get op).tail with | some y => D.decref y.obj (s4.put op fun e => { e with tail := none }) | none => s4 := by rcases q : (s4.get op).tail with _ | y <;> (rw [q] at h5; first | exact h5.1 rfl | exact h5.2 _ rfl)
  have e6 : s6 = match (s5.get op).extra with
      | some (attrib, children) => children.foldl (fun s c => D.decref c s) (match attrib with | some d => D.decref d (s5.put op fun e => { e with extra := none }) | none => s5.put op fun e => { e with extra := none })
      | none => s5 := by
    rcases q : (s5.get op).extra with _ | ⟨_ | x, l⟩
    · exact c q
    · exact d _ _ q _ (fun _ => rfl) (fun _ h => nomatch h)
    · exact d _ _ q _ (fun h => nomatch h) (fun _ h => by cases h; rfl)
  clear a b c d h3 h4 h5
  have e : elementDealloc D op s = D.decref (D.typeOf op) { s6 with el := fun x => if x = op then none else s6.el x } := by
    subst e6 e5 e4 e3 e2; rfl
  exact e

/-! Wrong functions, in a small world: the state of the outside is a log. -/
/-- The type 1 is static, 2 is Element of the module 5, 3 a class of Python on it, 4 Element of the module 6, 7 a class on 4 and 2, 8 a class of the module 9 of another definition on 2. `copy.deepcopy` is 21, and so on; the capsule is 23. -/
def GE (bad : Nat := 0) (c : Capi := ⟨"pyexpat.expat_CAPI 1.1".toList.map Char.toNat ++ [0, 7], 40, (2, 9, 0)⟩) : GIO W :=
  let call (n : Nat) : M (MW W) Obj := fun s => if n = bad then (.error (.user n), s) else (.ok n, { s with w := { s.w with w := s.w.w ++ [n] } })
  { theDef := 50
    mro := fun c => if c = 2 then [2, 1] else if c = 3 then [3, 2, 1] else if c = 4 then [4, 1] else if c = 7 then [7, 4, 2, 1] else if c = 8 then [8, 2, 1] else [1]
    isHeap := fun c => c != 1
    moduleOf := fun c => if c = 2 then some 5 else if c = 4 then some 6 else if c = 8 then some 9 else none
    newType := fun _ n s _ => call ((match s with | .elementIter => 11 | .treeBuilder => 12 | .element => 13 | .xmlParser => 14) + 1000 * n.length)
    importAttr := fun m _ => call (if m = "copy" then 21 else 23)
    importModule := fun _ => call 22
    pointer := fun x _ => do let _ ← call (100 + x); return c
    intern := fun t => call (200 + (t.toList.map Char.toNat).foldl (· + ·) 0)
    exc := fun n => n.length
    newException := fun _ b _ => call (if b = some 11 then 24 else 25)
    ready := fun _ => pure ()
    typeName := fun x => toString x
    setItem := fun _ n x => do let _ ← call (3000 + 10 * x + n.length)
    sizeofCapi := 40
    version := (2, 9, 0) }
def sG (st : MState := newState) : SM W := { el := fun _ => none, it := fun _ => none, tb := fun _ => none, next := 100, reprs := [], w := ⟨fun x => if x = 5 then some ⟨50, some st⟩ else if x = 6 then some ⟨50, some newState⟩ else if x = 9 then some ⟨51, some newState⟩ else if x = 10 then some ⟨50, none⟩ else none, fun _ => 0, 3, []⟩ }
/-- The first module that has a state; a state for each module; the last one -/
def wGa : Obj → SM W → Option Obj := fun _ s => stateOf 5 s
def wGb : Obj → SM W → Option Obj := fun m _ => some m
def wGc : Obj → SM W → Option Obj := fun _ _ => none
theorem wGa_no : ¬StateOfLaw wGa := fun h => absurd ((h 6 (sG)).1 50 newState rfl) (by decide)
theorem wGb_no : ¬StateOfLaw wGb := fun h => absurd ((h 10 (sG)).2 50 rfl) (by decide)
theorem wGc_no : ¬StateOfLaw wGc := fun h => absurd ((h 6 (sG)).1 50 newState rfl) (by decide)
abbrev Gc := GIO W → Obj → SM W → Option Obj
/-- By the mro; the state of the first module; the module of the last class -/
def wCa : Gc := stateByType
def wCb : Gc := fun _ _ s => stateOf 5 s
def wCc : Gc := fun E c s => ((E.mro c).reverse.findSome? E.moduleOf).bind fun m => stateOf m s
theorem wCa_no : ¬StateByClsLaw wCa := fun h => absurd ((h (GE) 3 (sG)).2.2.1 rfl rfl) (by decide +kernel)
theorem wCb_no : ¬StateByClsLaw wCb := fun h => absurd ((h (GE) 4 (sG)).1 6 50 newState rfl rfl rfl) (by decide +kernel)
theorem wCc_no : ¬StateByClsLaw wCc := fun h => absurd ((h (GE) 8 (sG)).1 9 51 newState rfl rfl rfl) (by decide +kernel)
/-- Only the class itself; the first module of the mro, whatever it was made from; the last class -/
def wTa : Gc := stateByCls
def wTb : Gc := fun E c s => ((E.mro c).findSome? E.moduleOf).bind fun m => stateOf m s
def wTc : Gc := wCc
theorem type_at {f : Gc} (h : StateByTypeLaw f) : f (GE) 3 (sG) = some 5 ∧ f (GE) 7 (sG) = some 6 ∧ f (GE) 8 (sG) = some 5 := by
  have nn : ∀ x k, x = 3 ∨ x = 7 → ¬Ours (GE) (sG) x k := fun x k hx o => by rcases hx with rfl | rfl <;> exact nomatch o.2.1
  have n8 : ∀ k, ¬Ours (GE) (sG) 8 k := fun k o => by
    have a := o.2.1; have : k = 9 := (Option.some.inj a).symm
    subst this; obtain ⟨st, h⟩ := o.2.2; exact absurd (show 51 = 50 from congrArg (fun x => (x.map (·.token)).getD 0) h) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact ((h (GE) 3 (sG) ⟨_, rfl⟩ (fun h => nomatch h)).1 [3] 2 [1] 5 rfl (fun x m k => nn x k (.inl (by simpa using m))) ⟨rfl, rfl, _, rfl⟩).1 _ rfl
  · exact ((h (GE) 7 (sG) ⟨_, rfl⟩ (fun h => nomatch h)).1 [7] 4 [2, 1] 6 rfl (fun x m k => nn x k (.inr (by simpa using m))) ⟨rfl, rfl, _, rfl⟩).1 _ rfl
  · exact ((h (GE) 8 (sG) ⟨_, rfl⟩ (fun h => nomatch h)).1 [8] 2 [1] 5 rfl (fun x m k => by rw [List.mem_singleton.1 m]; exact n8 k) ⟨rfl, rfl, _, rfl⟩).1 _ rfl
theorem wTa_no : ¬StateByTypeLaw wTa := fun h => absurd (type_at h).1 (by decide +kernel)
theorem wTb_no : ¬StateByTypeLaw wTb := fun h => absurd (type_at h).2.2 (by decide +kernel)
theorem wTc_no : ¬StateByTypeLaw wTc := fun h => absurd (type_at h).2.1 (by decide +kernel)

abbrev Ge := GIO W → Obj → M (MW W) Unit
def obG {α : Type} (z : Except Exc α × SM W) : Except Exc α × Option Mod × List Nat × Nat × W := (z.1, z.2.w.mods 5, [50, 51].map z.2.w.index, z.2.w.nextIndex, z.2.w.w)
/-- The types are made again; the smaller struct is taken; only the first number of the version is looked at; the class ParseError is not kept in the state; the iterator is published too; a pyexpat without its capsule is passed over; the types come before the exception -/
def wEa : Ge := fun E m => do modify fun s => setM s m fun t => { t with elementIter := none, treeBuilder := none, element := none, xmlParser := none }; moduleExec E m
def wEb : Ge := fun E => moduleExec { E with sizeofCapi := 0 }
def wEc : Ge := fun E => moduleExec { E with pointer := fun x n => do let c ← E.pointer x n; return { c with version := (c.version.1, E.version.2) } }
def wEd : Ge := fun E m => do moduleExec E m; modify fun s => setM s m fun t => { t with parseError := none }
def wEe : Ge := fun E m => do moduleExec E m; let t ← now fun s => mst s m; addType E m (t.elementIter.getD 0)
def wEf : Ge := fun E m s => match moduleExec E m s with | (.error (.user 23), s) => (.ok (), s) | r => r
def wEg : Ge := fun E m s => match moduleExec E m s with | (.error e, _) => (.error e, s) | r => r
/-- ParseError is an Exception, no SyntaxError; a failed call leaves the old value in its field; the types have the names of the C module -/
def wEh : Ge := fun E => moduleExec { E with newException := fun n _ d => E.newException n (some (E.exc "Exception")) d }
def wEi : Ge := fun E m s => match moduleExec E m s with | (.error e, s') => (.error e, setM s' m fun t => { t with deepcopy := t.deepcopy.or (mst s m).deepcopy, sTail := t.sTail.or (mst s m).sTail }) | r => r
def wEj : Ge := fun E => moduleExec { E with newType := fun m n k b => E.newType m (if k = .element then "_elementtree.Element" else n) k b }
theorem fill_elim {m : Obj} {call : M (MW ω) α} {put : Option α → MState → MState} {k : Unit → M (MW ω) β} {s : SM ω} {z : Except Exc β × SM ω} {P : α → SM ω → Prop} (h : Sets m call put s z P) (H : ∀ x s', P x s' → z = k () s') : z = (fill m call put >>= k) s :=
  (then_elim (k := fun _ => k ()) (sets_iff.1 h) H).trans fill_bind.symm
theorem create_elim {E : GIO ω} {m : Obj} {field : MState → Option Obj} {put : Option Obj → MState → MState} {spec : Spec} {k : Unit → M (MW ω) β} {s : SM ω} {z : Except Exc β × SM ω} {P : SM ω → Prop} (h : Creates E m field put spec spec.name s z P) (H : ∀ s', P s' → z = k () s') : z = (createType E m field put spec >>= k) s := by
  by_cases g : field (mst s m) = none
  · rw [fill_elim (k := k) (put := put) (h.2 g) fun x s' h => H _ h]; simp only [createType, bind_run, now_run, ite_run, g, Option.isSome_none, Bool.false_eq_true, if_false]
  · rw [H s (h.1 g)]; simp only [createType, bind_run, now_run, ite_run, Option.isSome_iff_ne_none.2 g, if_true, pure_run]
theorem publish_elim {E : GIO ω} {m t : Obj} {l : List Obj} {s : SM ω} {z : Except Exc Unit × SM ω} {P : SM ω → Prop} (h : Publishes E m t s z P) (H : ∀ s', P s' → z = addTypes E m l s') : z = addTypes E m (t :: l) s := by
  refine (then_elim (k := fun _ => E.setItem m (E.typeName t) t >>= fun _ => addTypes E m l) h fun _ s' h => then_elim h fun _ s' h => H s' h).trans ?_
  simp only [addTypes, addType, bind_run]; rcases E.ready t s with ⟨_ | _, _⟩ <;> rfl
/-- The law fixes the outcome of each run. -/
theorem exec_unique {f : GIO ω → Obj → M (MW ω) Unit} (h : ModuleExecLaw f) (E : GIO ω) (m : Obj) (s : SM ω) : f E m s = moduleExec E m s := by
  have h := h E m s
  revert h
  generalize f E m s = z
  intro h
  refine create_elim h fun s h => create_elim h fun s h => create_elim h fun s h => create_elim h fun s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => ?_
  rw [bind_run, now_run]
  refine then_elim (sets_iff.1 (h _ rfl)) fun c s h => ?_
  cases q : usable E c with
  | false => rw [if_pos rfl]; exact h.1 fun g => by rw [usable_iff.2 g] at q; exact nomatch q
  | true =>
    rw [if_neg (by decide)]
    refine fill_elim (h.2 (usable_iff.1 q)) fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => fill_elim h fun x s h => ?_
    rcases g : E.newException "xml.etree.ElementTree.ParseError" (some (E.exc "SyntaxError")) none s with ⟨e | y, s'⟩
    · rw [h.1 e s' g]; simp only [bind_run, trying, g, modify_run, addObject, err_run, Except.toOption]
    · have h := then_elim (k := fun _ => now (fun s => mst s m) >>= fun t => addTypes E m [t.element.getD 0, t.treeBuilder.getD 0, t.xmlParser.getD 0]) (h.2 y s' g) fun _ s h => by
        rw [bind_run, now_run]
        exact publish_elim (h _ _ _ rfl rfl rfl) fun s h => publish_elim h fun s h => publish_elim h fun s h => h
      rw [h]; simp only [bind_run, trying, g, modify_run, addObject, Except.toOption]
macro "ne " h:term " at " E:term " and " s:term : term => `(absurd (congrArg obG (exec_unique $h $E 5 $s)) (by decide +kernel))
theorem wEa_no : ¬ModuleExecLaw wEa := fun h => ne h at (GE) and (sG { newState with element := some 77 })
theorem wEb_no : ¬ModuleExecLaw wEb := fun h => ne h at (GE 0 ⟨"pyexpat.expat_CAPI 1.1".toList.map Char.toNat, 39, (2, 9, 0)⟩) and (sG)
theorem wEc_no : ¬ModuleExecLaw wEc := fun h => ne h at (GE 0 ⟨"pyexpat.expat_CAPI 1.1".toList.map Char.toNat, 40, (2, 9, 1)⟩) and (sG)
theorem wEd_no : ¬ModuleExecLaw wEd := fun h => ne h at (GE) and (sG)
theorem wEe_no : ¬ModuleExecLaw wEe := fun h => ne h at (GE) and (sG)
theorem wEf_no : ¬ModuleExecLaw wEf := fun h => ne h at (GE 23) and (sG)
theorem wEg_no : ¬ModuleExecLaw wEg := fun h => ne h at (GE 22) and (sG)
theorem wEh_no : ¬ModuleExecLaw wEh := fun h => ne h at (GE) and (sG)
theorem wEi_no : ¬ModuleExecLaw wEi := fun h => ne h at (GE 21) and (sG { newState with deepcopy := some 77 })
theorem wEj_no : ¬ModuleExecLaw wEj := fun h => ne h at (GE) and (sG)

abbrev Gi := GIO W → M (MW W) (Obj × Def W)
/-- A new index each time; without the promise for interpreters; `module_exec` is not in the slots; no state; the index 0 stays -/
def wIa : Gi := fun E => do modify fun s => { s with w := { s.w with index := fun _ => 0 } }; pyInit E
def wIb : Gi := fun E => do let r ← pyInit E; return (r.1, { r.2 with slots := [.abi, .exec (moduleExec E), .gilNotUsed] })
def wIc : Gi := fun E => do let r ← pyInit E; return (r.1, { r.2 with slots := [.abi, .perInterpreterGil, .gilNotUsed] })
def wId : Gi := fun E => do let r ← pyInit E; return (r.1, { r.2 with hasState := false })
def wIe : Gi := fun E => return (E.theDef, theModule E)
theorem wIa_no : ¬PyInitLaw wIa := fun h => by
  let s : SM W := { sG with w := { (sG).w with index := fun _ => 7 } }
  obtain ⟨d, s', h, -, -, -, -, g, -⟩ := h (GE) s
  have e : (wIa (GE) s).2.w.index 50 = 7 := by rw [h, g (by decide)]
  exact absurd e (by decide +kernel)
theorem init_slots {f : Gi} (h : PyInitLaw f) {d : Def W} {s'} (e : f (GE) (sG) = (.ok (50, d), s')) : d.hasState = true ∧ d.slots.length = 4 := by
  obtain ⟨d', s'', h, -, -, a, ⟨g, b, -⟩, -⟩ := h (GE) (sG)
  rw [e] at h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h
  rw [h.1.2, b]; exact ⟨a, rfl⟩
theorem wIb_no : ¬PyInitLaw wIb := fun h => absurd (init_slots h rfl).2 (by decide)
theorem wIc_no : ¬PyInitLaw wIc := fun h => absurd (init_slots h rfl).2 (by decide)
theorem wId_no : ¬PyInitLaw wId := fun h => absurd (init_slots h rfl).1 (by decide)
theorem wIe_no : ¬PyInitLaw wIe := fun h => by
  obtain ⟨d, s', h, -, -, -, -, -, g⟩ := h (GE) (sG)
  have e : (wIe (GE) (sG)).2.w.index 50 = 3 := by rw [h, g rfl]; rfl
  exact absurd e (by decide +kernel)

abbrev Gd := DIO W → Obj → DS W → DS W
/-- Each step is in the log, with what the element 10 still has then. -/
def DW : DIO W :=
  let note (n : Nat) (s : DS W) : DS W := let e := s.get 10; { s with w := s.w ++ [100 * n + (if (s.el 10).isSome then 32 else 0) + (if e.tag.isSome then 16 else 0) + (if e.text.isSome then 8 else 0) + (if e.tail.isSome then 4 else 0) + (if e.extra.isSome then 2 else 0)] }
  { untrack := fun _ => note 1, clearWeakRefs := fun _ => note 2, decref := fun x => note x, typeOf := fun _ => 9 }
def sW (w : Bool := true) : DS W := ⟨fun x => if x = 10 then some ⟨some 40, some ⟨41, true⟩, some ⟨42, false⟩, some (some 43, [44, 45]), w⟩ else none, []⟩
/-- Weak references are not told; they are told last; the object goes before its field is NULL; the children come before the dict; the text is forgotten; the children from the last to the first -/
def wFa : Gd := fun D => elementDealloc { D with clearWeakRefs := fun _ s => s }
def wFb : Gd := fun D op s => D.clearWeakRefs op (elementDealloc { D with clearWeakRefs := fun _ s => s } op s)
def wFc : Gd := fun D op s => elementDealloc D op (match (s.get op).tag with | some x => (D.decref x s).put op fun e => { e with tag := none } | none => s)
def wFd : Gd := fun D op s => elementDealloc D op (s.put op fun e => { e with extra := e.extra.map fun x => (none, x.2 ++ x.1.toList) })
def wFe : Gd := fun D op s => elementDealloc D op (s.put op fun e => { e with text := none })
def wFf : Gd := fun D op s => elementDealloc D op (s.put op fun e => { e with extra := e.extra.map fun x => (x.1, x.2.reverse) })
theorem lets_some {D : DIO ω} {op y : Obj} {x : Option Obj} {clear : DElem → DElem} {s : DS ω} (h : x = some y) : Lets D op x clear s (D.decref y (s.put op clear)) := ⟨fun g => (nomatch h.symm.trans g), fun u g => by cases h.symm.trans g; rfl⟩
theorem dealloc_at {f : Gd} (h : ElementDeallocLaw f) : (f DW 10 (sW)).w = (elementDealloc DW 10 (sW)).w := by
  have := h DW 10 (sW) _ (fun _ => rfl) (fun h => absurd h (by decide)) _ (lets_some (y := 40) rfl) _ (lets_some (y := 41) rfl) _ (lets_some (y := 42) rfl)
    ([44, 45].foldl (fun s c => DW.decref c s) (DW.decref 43 (DS.put _ 10 fun e => { e with extra := none }))) (fun h => absurd h (by decide)) (fun a l e t _ g => by
      have e : some (some 43, [44, 45]) = some (a, l) := e
      cases e; rw [g 43 rfl])
  rw [this]; rfl
theorem wFa_no : ¬ElementDeallocLaw wFa := fun h => absurd (dealloc_at h) (by decide +kernel)
theorem wFb_no : ¬ElementDeallocLaw wFb := fun h => absurd (dealloc_at h) (by decide +kernel)
theorem wFc_no : ¬ElementDeallocLaw wFc := fun h => absurd (dealloc_at h) (by decide +kernel)
theorem wFd_no : ¬ElementDeallocLaw wFd := fun h => absurd (dealloc_at h) (by decide +kernel)
theorem wFe_no : ¬ElementDeallocLaw wFe := fun h => absurd (dealloc_at h) (by decide +kernel)
theorem wFf_no : ¬ElementDeallocLaw wFf := fun h => absurd (dealloc_at h) (by decide +kernel)
end PyLean.TextLibs.EtC
