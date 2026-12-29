import PyLean.TextLibs.EtC.Build
import PyLean.TextLibs.EtC.MethodsLaw

/-! Laws of `Build.lean`. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}

/-- Nothing is built, `this` and `last` are None, the stack has 20 places, and there are no factories and no events. -/
def BuilderNewLaw (f : BIO ω → M ω Obj) : Prop := ∀ E s, f E s = (.ok s.next, s.addB
  { root := none, this := E.none, last := E.none, lastForTail := none, data := none, stack := List.replicate 20 none, index := 0, elementFactory := none, commentFactory := none, piFactory := none, eventsAppend := none,
    startEvent := none, endEvent := none, startNsEvent := none, endNsEvent := none, commentEvent := none, piEvent := none, insertComments := false, insertPis := false })
/-- None as a factory: no factory for elements; for comments and pis the one of the module, if there is one. Without a factory the insert flag is off. All else of the builder stays, also what is built, if it is called again. -/
def BuilderInitLaw (f : BIO ω → Obj → Obj → Obj → Obj → Bool → Bool → M ω Unit) : Prop := ∀ E self element comment pi ic ip s, ∀ e c p,
  (element = E.none → e = none) → (element ≠ E.none → e = some element) →
  (comment = E.none → c = (E.factories s.w).1) → (comment ≠ E.none → c = some comment) → (pi = E.none → p = (E.factories s.w).2) → (pi ≠ E.none → p = some pi) →
  f E self element comment pi ic ip s = (.ok (), s.putB self { s.bld self with elementFactory := e, commentFactory := c, piFactory := p, insertComments := c.isSome && ic, insertPis := p.isSome && ip })
/-- Both arguments are checked before anything is set, the one for comments first. The answer is a new tuple of the old ones, with None for one that was not set. -/
def SetFactoriesLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E comment pi s, let z := f E comment pi s
  let Bad (x : Obj) : Prop := E.isCallable x = false ∧ x ≠ E.none
  (Bad comment → z = (.error (typeError ("Comment factory must be callable, not " ++ cut 100 (E.tpName comment))), s)) ∧
  (¬Bad comment → Bad pi → z = (.error (typeError ("PI factory must be callable, not " ++ cut 100 (E.tpName pi))), s)) ∧
  (¬Bad comment → ¬Bad pi → Then (E.newTuple [(E.factories s.w).1.getD E.none, (E.factories s.w).2.getD E.none]) s z fun t s =>
    z = (.ok t, { s with w := E.setPiFactory (if pi = E.none then none else some pi) (E.setCommentFactory (if comment = E.none then none else some comment) s.w) }))
/-- How the data `d` that was collected becomes the text or the tail of the element `e`. An exact Element without one gets the object itself, and a list is still to be joined; a list that is still to be joined gets the data at its end; in all other cases the attribute is read, the data is joined, added to it if it is not None, and set. After an exception the data is still there. -/
def Extends (E : BIO ω) (self e : Obj) (tail : Bool) (d : Obj) (s : S ω) (z : Except Exc Unit × S ω) : Prop :=
  let p := if tail = true then (s.get e).tail else (s.get e).text
  let name := if tail = true then "tail" else "text"
  let Done (s : S ω) := z = (.ok (), s.putB self { s.bld self with data := none })
  (isElemExact E.toIO e s = true → p.obj = E.none →
    (tail = false → Done (s.put e { s.get e with text := ⟨d, E.isListExact d⟩ })) ∧ (tail = true → Done (s.put e { s.get e with tail := ⟨d, E.isListExact d⟩ }))) ∧
  (isElemExact E.toIO e s = true → p.obj ≠ E.none → p.joined = true → Then (E.extend p.obj d) s z fun _ s => Done s) ∧
  (isElemExact E.toIO e s = false ∨ (p.obj ≠ E.none ∧ p.joined = false) → Then (E.getAttr e name) s z fun prev s => ∀ d, (s.bld self).data = some d →
    Then (E.join E.emptyStr d) s z fun j s => let Set (j : Obj) (s : S ω) := Then (E.setAttr e name j) s z fun _ s => Done s
      (prev = E.none → Set j s) ∧ (prev ≠ E.none → Then (E.plus prev j) s z Set))
def ExtendLaw (f : BIO ω → Obj → Obj → Bool → M ω Unit) : Prop := ∀ E self e tail d s, (s.bld self).data = some d → Extends E self e tail d s (f E self e tail s)
/-- Without data nothing happens. The data is the tail of the node that takes a tail, if there is one, and else the text of the last one. -/
def FlushLaw (f : BIO ω → Obj → M ω Unit) : Prop := ∀ E self s, let b := s.bld self
  (b.data = none → f E self s = (.ok (), s)) ∧
  ∀ d, b.data = some d → (b.lastForTail = none → Extends E self b.last false d s (f E self s)) ∧ ∀ e, b.lastForTail = some e → Extends E self e true d s (f E self s)
/-- An exact Element gets the child as its last one, and only an Element; for any other object its method `append` is called. -/
def Adds (E : BIO ω) (e c : Obj) (s : S ω) (z : Except Exc Unit × S ω) : Prop :=
  (isElemExact E.toIO e s = true → (isElem c s = false → z = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName c) ++ "\"")), s)) ∧
    (isElem c s = true → Small (s.get e).extra 1 → ∀ y, Appended s e c y → z = (.ok (), s.put e { s.get e with extra := some y }))) ∧
  (isElemExact E.toIO e s = false → Then (E.method e "append" c) s z fun _ s => z = (.ok (), s))
def AddChildLaw (f : BIO ω → Obj → Obj → M ω Unit) : Prop := ∀ E e c s, Adds E e c s (f E e c s)
/-- Without an action nothing happens; else a new tuple (action, node) goes to the function for events, and its answer is dropped. -/
def Reports (E : BIO ω) (self : Obj) (action : Option Obj) (node : Obj) (s : S ω) (z : Except Exc β × S ω) (k : S ω → Prop) : Prop := (action = none → k s) ∧
  ∀ a, action = some a → Then (E.newTuple [a, node]) s z fun event s => ∀ g, (s.bld self).eventsAppend = some g → Then (E.call g [event]) s z fun _ s => k s
def EventLaw (f : BIO ω → Obj → Option Obj → Obj → M ω Unit) : Prop := ∀ E self action node s, let z := f E self action node s; Reports E self action node s z fun s' => z = (.ok (), s')
/-- `start(tag, attrib)`: first the data is given away. Then the node is made, by the factory with the tag and the dict (a new one if there is none), or as an Element with that dict itself. From here on no node takes a tail. The node becomes the last child of `this`; without one it is the root, and a second root is a ParseError. `this` goes on the stack, and the node is `this` and the last one; then the event; the node is the answer. After an exception all that was done before stays. -/
def Starts (E : BIO ω) (self tag : Obj) (attrib : Option Obj) (s : S ω) (z : Except Exc Obj × S ω) : Prop :=
  let End (this node : Obj) (s : S ω) := ∀ st, ((s.bld self).index < (s.bld self).stack.length → st = (s.bld self).stack.set (s.bld self).index (some this)) → ((s.bld self).stack.length ≤ (s.bld self).index → st = (s.bld self).stack ++ [some this]) →
    Reports E self (s.bld self).startEvent node (s.putB self { s.bld self with stack := st, index := (s.bld self).index + 1, this := node, last := node }) z fun s => z = (.ok node, s)
  let Node (node : Obj) (s : S ω) := let this := (s.bld self).this; let b := { s.bld self with lastForTail := none }
    (this ≠ E.none → Then (addChild E this node) (s.putB self b) z fun _ s => End this node s) ∧
    (this = E.none → (b.root ≠ none → z = (.error parseError, s.putB self b)) ∧ (b.root = none → End this node (s.putB self { b with root := some node })))
  Then (flushData E self) s z fun _ s =>
    ((s.bld self).elementFactory = none → Then (newElement E.toIO tag attrib) s z Node) ∧
    ∀ g, (s.bld self).elementFactory = some g → (∀ d, attrib = some d → Then (E.call g [tag, d]) s z Node) ∧ (attrib = none → Then E.newDict s z fun d s => Then (E.call g [tag, d]) s z Node)
def StartLaw (f : BIO ω → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self tag attrib s, Starts E self tag attrib s (f E self tag attrib s)
def StartMethodLaw (f : BIO ω → Obj → Obj → Obj → M ω Obj) : Prop := ∀ E self tag attrs s, Starts E self tag (some attrs) s (f E self tag attrs s)
/-- Data before the first node is dropped. The first piece is kept as it is; with the second one it goes into a new list; more pieces are appended to a list, also if that list is itself the first piece. Only if the first piece is bytes that nobody else holds and the new one is a single byte, it becomes longer. The answer is None. -/
def DataLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E self data s, let z := f E self data s; let b := s.bld self
  let Keep (d : Obj) (s : S ω) := z = (.ok E.none, s.putB self { s.bld self with data := some d })
  let Bytes (d : Obj) : Prop := E.isBytesExact d = true ∧ E.unique d s = true ∧ E.isBytesExact data = true ∧ ∃ c, E.chars data = [c]
  (b.data = none → b.last = E.none → z = (.ok E.none, s)) ∧ (b.data = none → b.last ≠ E.none → Keep data s) ∧
  ∀ d, b.data = some d → (∀ c, E.chars data = [c] → Bytes d → Then (E.grow d c) s z Keep) ∧
    (¬Bytes d → E.isListExact d = true → Then (E.append d data) s z fun _ s => z = (.ok E.none, s)) ∧
    (¬Bytes d → E.isListExact d = false → Then (E.newList [d, data]) s z Keep)
/-- `end(tag)`: the tag is not looked at. First the data is given away. IndexError without an open node; else `this` is the answer, the last one and the one that takes a tail, and what was on the stack is `this` again. -/
def EndLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E self tag s, let z := f E self tag s
  Then (flushData E self) s z fun _ s => let b := s.bld self
    (b.index = 0 → z = (.error (.py (.indexError "pop from empty stack")), s)) ∧
    ∀ k p, b.index = k + 1 → b.stack[k]? = some (some p) → Reports E self b.endEvent b.this (s.putB self { b with last := b.this, lastForTail := some b.this, index := k, this := p }) z fun s => z = (.ok b.this, s)
/-- What a new comment or processing instruction `c` does: it becomes a child of `this`, if there is one and the flag is set, and the node that takes a tail; then the event of its kind, if there are events; it is the answer. -/
def Inserts (E : BIO ω) (self c : Obj) (insert : Builder → Bool) (kind : Builder → Option Obj) (made : Bool) (s : S ω) (z : Except Exc Obj × S ω) : Prop :=
  let End (s : S ω) := ((s.bld self).eventsAppend = none → z = (.ok c, s)) ∧ ((s.bld self).eventsAppend ≠ none → Reports E self (kind (s.bld self)) c s z fun s => z = (.ok c, s))
  (made = true ∧ insert (s.bld self) = true ∧ (s.bld self).this ≠ E.none → Then (addChild E (s.bld self).this c) s z fun _ s => End (s.putB self { s.bld self with lastForTail := some c })) ∧
  (made = false ∨ insert (s.bld self) = false ∨ (s.bld self).this = E.none → End s)
/-- `comment(text)`: the data is given away; the factory is called with the text. Without a factory the text itself is the node, and it is never inserted. -/
def CommentLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E self text s, let z := f E self text s
  Then (flushData E self) s z fun _ s => (∀ g, (s.bld self).commentFactory = some g → Then (E.call g [text]) s z fun c s => Inserts E self c (·.insertComments) (·.commentEvent) true s z) ∧
    ((s.bld self).commentFactory = none → Inserts E self text (·.insertComments) (·.commentEvent) false s z)
/-- `pi(target, text)`: the same, with both arguments; without a factory the node is a new tuple of the two. -/
def Pis (E : BIO ω) (self target text : Obj) (s : S ω) (z : Except Exc Obj × S ω) : Prop :=
  Then (flushData E self) s z fun _ s => (∀ g, (s.bld self).piFactory = some g → Then (E.call g [target, text]) s z fun c s => Inserts E self c (·.insertPis) (·.piEvent) true s z) ∧
    ((s.bld self).piFactory = none → Then (E.newTuple [target, text]) s z fun c s => Inserts E self c (·.insertPis) (·.piEvent) false s z)
def PiLaw (f : BIO ω → Obj → Obj → Obj → M ω Obj) : Prop := ∀ E self target text s, Pis E self target text s (f E self target text s)
/-- The text may be omitted, and is None then. -/
def PiMethodLaw (f : BIO ω → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self target s, Pis E self target E.none s (f E self target none s) ∧ ∀ text, Pis E self target text s (f E self target (some text) s)
/-- The event has a new tuple (prefix, uri) as its node; nothing else changes, and the data is not given away. -/
def StartNsLaw (f : BIO ω → Obj → Obj → Obj → M ω Obj) : Prop := ∀ E self pfx uri s, let z := f E self pfx uri s; let b := s.bld self
  (b.eventsAppend = none ∨ b.startNsEvent = none → z = (.ok E.none, s)) ∧
  (b.eventsAppend ≠ none → b.startNsEvent ≠ none → Then (E.newTuple [pfx, uri]) s z fun parcel s => Reports E self b.startNsEvent parcel s z fun s => z = (.ok E.none, s))
def EndNsLaw (f : BIO ω → Obj → Obj → M ω Obj) : Prop := ∀ E self pfx s, let z := f E self pfx s; let b := s.bld self
  (b.eventsAppend = none ∨ b.endNsEvent = none → z = (.ok E.none, s)) ∧ (b.eventsAppend ≠ none → Reports E self b.endNsEvent pfx s z fun s => z = (.ok E.none, s))
/-- `close()`: the first node, or None. Whether nodes are still open is not looked at, and nothing changes. -/
def DoneLaw (f : BIO ω → Obj → M ω Obj) : Prop := ∀ E self s, (∀ r, (s.bld self).root = some r → f E self s = (.ok r, s)) ∧ ((s.bld self).root = none → f E self s = (.ok E.none, s))

/-! Proofs -/
theorem then_of {α β : Type} {m : M ω α} {k : α → M ω β} {s : S ω} {z : Except Exc β × S ω} {P : α → S ω → Prop} (hz : z = (m >>= k) s) (H : ∀ a s', z = k a s' → P a s') : Then m s z P := by
  simp only [Then]; rw [bind_run] at hz
  revert hz; rcases m s with ⟨_ | a, s'⟩
  · exact id
  · exact H a s'
theorem builderNew_law : BuilderNewLaw (ω := ω) builderNew := fun _ _ => rfl
theorem builderInit_law : BuilderInitLaw (ω := ω) builderInit := by
  intro E self element comment pi ic ip s e c p h1 h2 h3 h4 h5 h6
  have e1 : e = if element ≠ E.none then some element else none := by by_cases x : element = E.none <;> simp [x, h1, h2]
  have e2 : c = if comment = E.none then (E.factories s.w).1 else some comment := by by_cases x : comment = E.none <;> simp [x, h3, h4]
  have e3 : p = if pi = E.none then (E.factories s.w).2 else some pi := by by_cases x : pi = E.none <;> simp [x, h5, h6]
  subst e1 e2 e3
  rcases hf : E.factories s.w with ⟨_ | c, _ | p⟩ <;> by_cases x1 : element = E.none <;> by_cases x2 : comment = E.none <;> by_cases x3 : pi = E.none <;> simp [builderInit, x1, x2, x3, hf]
theorem setFactories_law : SetFactoriesLaw (ω := ω) setFactories := by
  intro E comment pi s
  refine ⟨fun h => ?_, fun h g => ?_, fun h g => ?_⟩
  · simp only [setFactories, ite_run, if_pos h]; rfl
  · simp only [setFactories, ite_run, if_neg h, if_pos g]; rfl
  · refine then_of (k := fun t => do
      modify fun s => { s with w := E.setCommentFactory (if comment = E.none then none else some comment) s.w }
      modify fun s => { s with w := E.setPiFactory (if pi = E.none then none else some pi) s.w }
      return t) ?_ fun _ _ h => h
    simp only [setFactories, ite_run, if_neg h, if_neg g, bind_run, now_run]
theorem extends_run {E : BIO ω} {self e : Obj} {tail : Bool} {d : Obj} {s : S ω} (hd : (s.bld self).data = some d) : Extends E self e tail d s (extendText E self e tail s) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h => ?_⟩
  · cases tail <;> simp at h2 <;> simp [extendText, hd, h1, h2, setText, setTail]
  · refine then_of (k := fun _ => updB self fun b => { b with data := none }) ?_ fun _ _ h => h
    simp only [extendText, bind_run, now_run, hd, ite_run, h1, true_and, if_neg h2, if_pos h3]
  · have c1 : ¬(isElemExact E.toIO e s = true ∧ (if tail = true then (s.get e).tail else (s.get e).text).obj = E.none) := by rintro ⟨a, b⟩; rcases h with h | h <;> simp_all
    have c2 : ¬(isElemExact E.toIO e s = true ∧ (if tail = true then (s.get e).tail else (s.get e).text).joined = true) := by rintro ⟨a, b⟩; rcases h with h | h <;> simp_all
    refine then_of (k := fun prev => do
      match ← now fun s => (s.bld self).data with
      | none => err undefinedNull
      | some d => do
        let joined ← listJoin E.toIO d
        let joined ← if prev ≠ E.none then E.plus prev joined else pure joined
        E.setAttr e (if tail = true then "tail" else "text") joined
        updB self fun b => { b with data := none }) ?_ ?_
    · simp only [extendText, bind_run, now_run, hd, ite_run, if_neg c1, if_neg c2]
      rfl
    · intro prev s1 hz d1 hd1
      simp only [bind_run, now_run, hd1] at hz
      refine then_of (m := E.join E.emptyStr d1) (k := fun joined => do
        let joined ← if prev ≠ E.none then E.plus prev joined else pure joined
        E.setAttr e (if tail = true then "tail" else "text") joined
        updB self fun b => { b with data := none }) hz ?_
      intro j s2 hz
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · simp only [bind_run, ite_run, hp, ne_eq, not_true, if_false, pure_run] at hz
        exact then_of (k := fun _ => updB self fun b => { b with data := none }) hz fun _ _ h => h
      · simp only [bind_run, ite_run, ne_eq, hp, not_false_eq_true, if_true] at hz
        refine then_of (m := E.plus prev j) (k := fun joined => do
          E.setAttr e (if tail = true then "tail" else "text") joined
          updB self fun b => { b with data := none }) hz ?_
        intro j s3 hz
        exact then_of (k := fun _ => updB self fun b => { b with data := none }) hz fun _ _ h => h
theorem extend_law : ExtendLaw (ω := ω) extendText := fun _ _ _ _ _ _ h => extends_run h
theorem flush_law : FlushLaw (ω := ω) flushData := by
  intro E self s b
  refine ⟨fun h => by simp [flushData, show (s.bld self).data = none from h], fun d h => ⟨fun g => ?_, fun e g => ?_⟩⟩
  · have : flushData E self s = extendText E self b.last false s := by simp [flushData, show (s.bld self).data = some d from h, show (s.bld self).lastForTail = none from g, b]
    exact this ▸ extends_run h
  · have : flushData E self s = extendText E self e true s := by simp [flushData, show (s.bld self).data = some d from h, show (s.bld self).lastForTail = some e from g]
    exact this ▸ extends_run h
theorem adds_run (E : BIO ω) (e c : Obj) (s : S ω) : Adds E e c s (addChild E e c s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : addChild E e c s = addSubelement E.toIO e c s := by simp [addChild, h]
    rw [this]
    exact ⟨fun g => by simp only [addSubelement, bind_run, now_run, ite_run, g, if_true]; rfl, fun g hs => (addSubelement_law E.toIO e c s hs).2 g⟩
  · exact then_of (k := fun _ => pure ()) (by simp [addChild, h]) fun _ _ h => h
theorem addChild_law : AddChildLaw (ω := ω) addChild := adds_run
theorem reports_of {β : Type} {E : BIO ω} {self : Obj} {action : Option Obj} {node : Obj} {s : S ω} {z : Except Exc β × S ω} {k : Unit → M ω β} {P : S ω → Prop} (hz : z = (appendEvent E self action node >>= k) s)
    (H : ∀ s', z = k () s' → P s') : Reports E self action node s z P := by
  refine ⟨fun h => ?_, fun a h => ?_⟩
  · subst h; exact H s hz
  · subst h
    refine then_of (m := E.newTuple [a, node]) (k := fun event => (do
      match ← now fun s => (s.bld self).eventsAppend with
      | none => err undefinedNull
      | some g => do let _ ← E.call g [event]; return () : M ω Unit) >>= k) ?_ ?_
    · rw [hz]; simp only [appendEvent, bind_run]; rcases E.newTuple [a, node] s with ⟨_ | _, _⟩ <;> rfl
    · intro ev s1 hz g hg
      refine then_of (m := E.call g [ev]) (k := k ∘ fun _ => ()) ?_ fun _ s2 h => H s2 h
      rw [hz]; simp only [bind_run, now_run, hg]; rcases E.call g [ev] s1 with ⟨_ | _, _⟩ <;> rfl
theorem event_law : EventLaw (ω := ω) appendEvent := fun E self action node s => reports_of (k := pure) (by simp only [bind_run, pure_run]; rcases appendEvent E self action node s with ⟨_ | _, _⟩ <;> rfl) fun _ h => h
/-- The second half of `handleStart` -/
def startRest (E : BIO ω) (self node : Obj) : M ω Obj := do
  let this ← now fun s => (s.bld self).this
  updB self fun b => { b with lastForTail := none }
  if this ≠ E.none then addChild E this node
  else if (← now fun s => (s.bld self).root).isSome = true then err parseError
  else updB self fun b => { b with root := some node }
  updB self fun b => { b with stack := if b.index < b.stack.length then b.stack.set b.index (some this) else b.stack ++ [some this], index := b.index + 1, this := node, last := node }
  appendEvent E self (← now fun s => (s.bld self).startEvent) node
  return node
def startEnd (E : BIO ω) (self this node : Obj) : M ω Obj := do
  updB self fun b => { b with stack := if b.index < b.stack.length then b.stack.set b.index (some this) else b.stack ++ [some this], index := b.index + 1, this := node, last := node }
  appendEvent E self (← now fun s => (s.bld self).startEvent) node
  return node
theorem handleStart_eq (E : BIO ω) (self tag : Obj) (attrib : Option Obj) : handleStart E self tag attrib = flushData E self >>= fun _ => makeNode E self tag attrib >>= startRest E self := rfl
theorem starts_run (E : BIO ω) (self tag : Obj) (attrib : Option Obj) (s : S ω) : Starts E self tag attrib s (handleStart E self tag attrib s) := by
  have hend : ∀ this node s {z : Except Exc Obj × S ω}, z = startEnd E self this node s → ∀ st, ((s.bld self).index < (s.bld self).stack.length → st = (s.bld self).stack.set (s.bld self).index (some this)) → ((s.bld self).stack.length ≤ (s.bld self).index → st = (s.bld self).stack ++ [some this]) →
      Reports E self (s.bld self).startEvent node (s.putB self { s.bld self with stack := st, index := (s.bld self).index + 1, this := node, last := node }) z fun s => z = (.ok node, s) := by
    intro this node s z hz st h1 h2
    refine reports_of (k := fun _ => pure node) ?_ fun _ h => h
    have : st = if (s.bld self).index < (s.bld self).stack.length then (s.bld self).stack.set (s.bld self).index (some this) else (s.bld self).stack ++ [some this] := by
      split
      · exact h1 ‹_›
      · exact h2 (Nat.not_lt.1 ‹_›)
    rw [hz, this]; simp only [startEnd, bind_run, updB_run, now_run, bld_put]
  have hnode : ∀ node s2, handleStart E self tag attrib s = startRest E self node s2 → let this := (s2.bld self).this; let b := { s2.bld self with lastForTail := none }
      let End (this node : Obj) (s : S ω) (z : Except Exc Obj × S ω) := ∀ st, ((s.bld self).index < (s.bld self).stack.length → st = (s.bld self).stack.set (s.bld self).index (some this)) → ((s.bld self).stack.length ≤ (s.bld self).index → st = (s.bld self).stack ++ [some this]) →
        Reports E self (s.bld self).startEvent node (s.putB self { s.bld self with stack := st, index := (s.bld self).index + 1, this := node, last := node }) z fun s => z = (.ok node, s)
      (this ≠ E.none → Then (addChild E this node) (s2.putB self b) (handleStart E self tag attrib s) fun _ s' => End this node s' (handleStart E self tag attrib s)) ∧
      (this = E.none → (b.root ≠ none → handleStart E self tag attrib s = (.error parseError, s2.putB self b)) ∧ (b.root = none → End this node (s2.putB self { b with root := some node }) (handleStart E self tag attrib s))) := by
    intro node s2 hz this b End
    refine ⟨fun h => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
    · refine then_of (k := fun _ => startEnd E self this node) ?_ fun _ s3 h => hend _ node s3 h
      rw [hz]; simp only [startRest, bind_run, now_run, updB_run, ite_run, ne_eq, show ¬(s2.bld self).this = E.none from h, not_false_eq_true, if_true]; rfl
    · rw [hz]; simp [startRest, show (s2.bld self).this = E.none from h, Option.isSome_iff_ne_none.2 (show (s2.bld self).root ≠ none from g), b]
    · refine hend _ node _ ?_
      rw [hz]; simp [startRest, startEnd, show (s2.bld self).this = E.none from h, show (s2.bld self).root = none from g, b, this]
  refine then_of (congrFun (handleStart_eq E self tag attrib) s) fun _ s1 hz => ?_
  refine ⟨fun g => ?_, fun g hg => ⟨fun d hd => ?_, fun hd => ?_⟩⟩
  · exact then_of (k := startRest E self) (by rw [hz]; simp only [makeNode, bind_run, now_run, g]) hnode
  · subst hd; exact then_of (k := startRest E self) (by rw [hz]; simp only [makeNode, bind_run, now_run, hg]) hnode
  · subst hd
    refine then_of (k := fun d => E.call g [tag, d] >>= startRest E self) (by rw [hz]; simp only [makeNode, bind_run, now_run, hg]; rcases E.newDict s1 with ⟨_ | _, _⟩ <;> rfl) fun d s2 h => then_of h hnode
theorem start_law : StartLaw (ω := ω) handleStart := starts_run
theorem startMethod_law : StartMethodLaw (ω := ω) startMethod := fun E self tag attrs s => starts_run E self tag (some attrs) s
theorem data_law : DataLaw (ω := ω) handleData := by
  intro E self data s z b Keep Bytes
  refine ⟨fun h g => ?_, fun h g => ?_, fun d h => ⟨fun c hc hb => ?_, fun hb hl => ?_, fun hb hl => ?_⟩⟩
  · simp [z, handleData, show (s.bld self).data = none from h, show (s.bld self).last = E.none from g]
  · simp [z, Keep, handleData, show (s.bld self).data = none from h, show (s.bld self).last ≠ E.none from g]
  · refine then_of (k := fun d => do updB self fun b => { b with data := some d }; return E.none) ?_ fun _ _ h => h
    simp only [z, handleData, bind_run, now_run, show (s.bld self).data = some d from h, ite_run, hb.1, hb.2.1, hb.2.2.1, hc, List.length_singleton, and_self, if_true, List.headD_cons]
  all_goals
    have hb : ¬(E.isBytesExact d = true ∧ E.unique d s = true ∧ E.isBytesExact data = true ∧ (E.chars data).length = 1) := fun ⟨a, b, c, e⟩ => hb ⟨a, b, c, List.length_eq_one_iff.1 e⟩
  · refine then_of (k := fun _ => pure E.none) ?_ fun _ _ h => h
    simp only [z, handleData, bind_run, now_run, show (s.bld self).data = some d from h, ite_run, if_neg hb, hl, if_true]
  · refine then_of (k := fun d => do updB self fun b => { b with data := some d }; return E.none) ?_ fun _ _ h => h
    simp only [z, handleData, bind_run, now_run, show (s.bld self).data = some d from h, ite_run, if_neg hb, hl, Bool.false_eq_true, if_false]
theorem dataMethod_law : DataLaw (ω := ω) dataMethod := data_law
theorem end_law : EndLaw (ω := ω) handleEnd := by
  intro E self tag s z
  refine then_of (m := flushData E self) (k := fun _ => do
    let b ← now fun s => s.bld self
    if b.index = 0 then err (.py (.indexError "pop from empty stack"))
    else match (b.stack[b.index - 1]?).join with
    | none => err undefinedNull
    | some p => do
      updB self fun b => { b with last := b.this, lastForTail := some b.this, index := b.index - 1, this := p }
      appendEvent E self b.endEvent b.this
      return b.this) rfl fun _ s1 hz => ⟨fun h => ?_, fun k p h g => ?_⟩
  · rw [hz]; simp [h]
  · refine reports_of (k := fun _ => pure (s1.bld self).this) ?_ fun _ h => h
    rw [hz]; simp [h, g]
theorem endMethod_law : EndLaw (ω := ω) endMethod := end_law
theorem inserts_run {E : BIO ω} {self c : Obj} {insert : Builder → Bool} {kind : Builder → Option Obj} {made : Bool} {s : S ω} {z : Except Exc Obj × S ω}
    (hz : z = ((if made = true then (do insertNode E self c (← now fun s => insert (s.bld self))) else pure () : M ω Unit) >>= fun _ => report E self kind c >>= fun _ => pure c) s) : Inserts E self c insert kind made s z := by
  have fin : ∀ s, z = (report E self kind c >>= fun _ => pure c) s → ((s.bld self).eventsAppend = none → z = (.ok c, s)) ∧ ((s.bld self).eventsAppend ≠ none → Reports E self (kind (s.bld self)) c s z fun s => z = (.ok c, s)) := by
    intro s hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hz]; simp [report, h]
    · refine reports_of (k := fun _ => pure c) ?_ fun _ h => h
      rw [hz]
      cases g : kind (s.bld self) <;> simp [report, g, Option.isSome_iff_ne_none.2 h, appendEvent]
  refine ⟨fun ⟨a, b, d⟩ => ?_, fun h => ?_⟩
  · refine then_of (k := fun _ => (do updB self fun b => { b with lastForTail := some c }; report E self kind c; pure c)) ?_ fun _ s1 h => fin _ h
    rw [hz]; simp only [a, if_true, insertNode, bind_run, now_run, ite_run, b, ne_eq, d, not_false_eq_true, and_self]
    rcases addChild E (s.bld self).this c s with ⟨_ | _, _⟩ <;> rfl
  · refine fin s (hz.trans ?_)
    rcases h with h | h | h <;> cases made <;> simp_all [insertNode]
theorem comment_law : CommentLaw (ω := ω) handleComment := by
  intro E self text s z
  refine then_of (m := flushData E self) (k := fun _ => do
    let comment ← match ← now fun s => (s.bld self).commentFactory with
      | some g => do
        let c ← E.call g [text]
        insertNode E self c (← now fun s => (s.bld self).insertComments)
        pure c
      | none => pure text
    report E self (·.commentEvent) comment
    return comment) rfl fun _ s1 hz => ⟨fun g h => ?_, fun h => ?_⟩
  · refine then_of (m := E.call g [text]) (k := fun c => (do insertNode E self c (← now fun s => (s.bld self).insertComments)) >>= fun _ => report E self (·.commentEvent) c >>= fun _ => pure c) ?_ fun c s2 h => inserts_run (by simpa using h)
    rw [hz]; simp only [bind_run, now_run, h]
    rcases E.call g [text] s1 with ⟨_ | c, s2⟩ <;> simp only []
    rcases insertNode E self c _ s2 with ⟨_ | _, _⟩ <;> rfl
  · exact inserts_run (by rw [hz]; simp [h])
theorem commentMethod_law : CommentLaw (ω := ω) commentMethod := comment_law
theorem pi_law : PiLaw (ω := ω) handlePi := by
  intro E self target text s
  refine then_of (m := flushData E self) (k := fun _ => do
    let pi ← match ← now fun s => (s.bld self).piFactory with
      | some g => do
        let c ← E.call g [target, text]
        insertNode E self c (← now fun s => (s.bld self).insertPis)
        pure c
      | none => E.newTuple [target, text]
    report E self (·.piEvent) pi
    return pi) rfl fun _ s1 hz => ⟨fun g h => ?_, fun h => ?_⟩
  · refine then_of (m := E.call g [target, text]) (k := fun c => (do insertNode E self c (← now fun s => (s.bld self).insertPis)) >>= fun _ => report E self (·.piEvent) c >>= fun _ => pure c) ?_ fun c s2 h => inserts_run (by simpa using h)
    rw [hz]; simp only [bind_run, now_run, h]
    rcases E.call g [target, text] s1 with ⟨_ | c, s2⟩ <;> simp only []
    rcases insertNode E self c _ s2 with ⟨_ | _, _⟩ <;> rfl
  · refine then_of (m := E.newTuple [target, text]) (k := fun c => report E self (·.piEvent) c >>= fun _ => pure c) ?_ fun c s2 h => inserts_run (by simpa using h)
    rw [hz]; simp only [bind_run, now_run, h]
theorem piMethod_law : PiMethodLaw (ω := ω) piMethod := fun E self target s => ⟨pi_law E self target E.none s, fun text => pi_law E self target text s⟩
theorem startNs_law : StartNsLaw (ω := ω) handleStartNs := by
  intro E self pfx uri s z b
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · simp only [b] at h; rcases h with h | h <;> simp [z, handleStartNs, h]
  · refine then_of (k := fun parcel => appendEvent E self b.startNsEvent parcel >>= fun _ => pure E.none) ?_ fun _ _ h => reports_of h fun _ h => h
    simp only [z, handleStartNs, bind_run, now_run, ite_run, if_pos (show (s.bld self).eventsAppend.isSome = true ∧ (s.bld self).startNsEvent.isSome = true from ⟨Option.isSome_iff_ne_none.2 h, Option.isSome_iff_ne_none.2 g⟩)]
    rcases E.newTuple [pfx, uri] s with ⟨_ | _, _⟩ <;> rfl
theorem endNs_law : EndNsLaw (ω := ω) handleEndNs := by
  intro E self pfx s z b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [b] at h; rcases h with h | h <;> simp [z, handleEndNs, report, h]
  · refine reports_of (k := fun _ => pure E.none) ?_ fun _ h => h
    have h : (s.bld self).eventsAppend.isSome = true := Option.isSome_iff_ne_none.2 h
    cases g : (s.bld self).endNsEvent <;> simp [z, b, handleEndNs, report, g, h, appendEvent]
theorem done_law : DoneLaw (ω := ω) builderDone := fun E self s => ⟨fun r h => by simp [builderDone, h], fun h => by simp [builderDone, h]⟩
theorem close_law : DoneLaw (ω := ω) closeMethod := done_law
end PyLean.TextLibs.EtC
