import PyLean.TextLibs.EtC.Expat
import PyLean.TextLibs.EtC.BuildLaw

/-! The laws of `Expat.lean`. The outcome of a handler is the exception that is set after it, and the heap: expat gets no answer. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω α β : Type}

/-- `z` is the outcome of a handler that runs `m` first: the exception of `m` is set and nothing else is done; after an answer `a` with the heap `s'`, `k a s'` holds. -/
def Next (m : M ω α) (s : S ω) (z : Option Exc × S ω) (k : α → S ω → Prop) : Prop := match m s with
  | (.ok a, s') => k a s'
  | (.error e, s') => z = (some e, s')
/-- The last call: its answer is dropped, its exception is set. -/
def Calls (m : M ω α) (s : S ω) (z : Option Exc × S ω) : Prop := Next m s z fun _ s => z = (none, s)
/-- An exception that is set already stays, and nothing is done; else `P`. -/
def Unless (f : H ω) (P : S ω → Option Exc × S ω → Prop) : Prop := (∀ e s, f (some e) s = (some e, s)) ∧ ∀ s, P s (f none s)
/-- What a method of the target gets: nothing if the target had none when the parser was made. -/
def Method (g : Option Obj) (s : S ω) (z : Option Exc × S ω) (k : Obj → Prop) : Prop := (g = none → z = (none, s)) ∧ ∀ x, g = some x → k x

/-- A name that was seen before gives the same str object again. Else the bytes, with `{` before them if a `}` is among them, are decoded, and the new str is kept under the bytes without the `{`. After a UnicodeDecodeError nothing is kept. -/
def UniversalLaw (f : XIO ω → List Nat → M ω Obj) : Prop := ∀ E name s, let z := f E name s; (∀ v, (E.names s.w).lookup name = some v → z = (.ok v, s)) ∧
  ((E.names s.w).lookup name = none → ∀ text, (125 ∈ name → text = 123 :: name) → (125 ∉ name → text = name) →
    Then (E.decode text) s z fun v s => z = (.ok v, { s with w := E.setNames ((name, v) :: E.names s.w) s.w }))
/-- The ParseError has the message, or the text of expat for the code, and the place; then the attributes `code` and `position` are set, and this object is raised. -/
def SetErrorLaw (f : XIO ω → Nat → Int → Int → Option (List Nat) → M ω Unit) : Prop := ∀ E code line column message s, ∀ t, (∀ m, message = some m → t = E.shown m) → (message = none → t = E.errorString code) →
  let z := f E code line column message s
  Then (E.newError (t ++ ": line " ++ toString line ++ ", column " ++ toString column)) s z fun error s => Then (E.newInt code) s z fun c s => Then (E.setAttr error "code" c) s z fun _ s =>
    Then (E.newInt line) s z fun l s => Then (E.newInt column) s z fun k s => Then (E.newTuple [l, k]) s z fun p s => Then (E.setAttr error "position" p) s z fun _ s => z = (.error (.user error), s)
/-- What is not `&name;` is not looked at. The name, without `&` and `;`, is looked up in the dict `entity`; its value goes to the target as data, as the object itself. A name that is not there is a ParseError with code 11 and at most 100 bytes of `&name;`. -/
def DefaultLaw (f : XIO ω → Parser → List Nat → H ω) : Prop := ∀ E p data,
  (data.length < 2 ∨ data.head? ≠ some 38 → ∀ e s, f E p data e s = (e, s)) ∧
  ∀ name last, data = 38 :: name ++ [last] → Unless (f E p data) fun s z => Next (E.decode name) s z fun key s => Next (E.dictGet p.entity key) s z fun v s =>
    (∀ value, v = some value → (E.isBuilder p.target = true → Calls (handleData E.toBIO p.target value) s z) ∧ (E.isBuilder p.target = false → Method p.data s z fun g => Calls (E.call g [value]) s z)) ∧
    (v = none → Calls (setError E 11 (E.position s.w).1 (E.position s.w).2 (some ([117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 101, 110, 116, 105, 116, 121, 32] ++ data.take 100))) s z)
/-- The attributes go into the dict one after the other: the name, its value, the entry. -/
def Attributes (E : XIO ω) (d : Obj) (z : Option Exc × S ω) (k : S ω → Prop) : List (List Nat × List Nat) → S ω → Prop
  | [], s => k s
  | (n, v) :: l, s => Next (universal E n) s z fun n s => Next (E.decode v) s z fun v s => Next (E.dictSet d n v) s z fun _ s => Attributes E d z k l s
/-- The tag first, then the attributes, if there are any, in a new dict. A TreeBuilder gets no dict if there are none; the method of another target gets a new empty one. -/
def StartHandlerLaw (f : XIO ω → Parser → List Nat → List (List Nat × List Nat) → H ω) : Prop := ∀ E p tag attrs, Unless (f E p tag attrs) fun s z =>
  let Go (tag : Obj) (a : Option Obj) (s : S ω) := (E.isBuilder p.target = true → Calls (handleStart E.toBIO p.target tag a) s z) ∧
    (E.isBuilder p.target = false → Method p.start s z fun g => (∀ d, a = some d → Calls (E.call g [tag, d]) s z) ∧ (a = none → Next E.newDict s z fun d s => Calls (E.call g [tag, d]) s z))
  Next (universal E tag) s z fun tag s => (attrs = [] → Go tag none s) ∧ (attrs ≠ [] → Next E.newDict s z fun d s => Attributes E d z (Go tag (some d)) attrs s)
def DataHandlerLaw (f : XIO ω → Parser → List Nat → H ω) : Prop := ∀ E p data, Unless (f E p data) fun s z => Next (E.decode data) s z fun x s =>
  (E.isBuilder p.target = true → Calls (handleData E.toBIO p.target x) s z) ∧ (E.isBuilder p.target = false → Method p.data s z fun g => Calls (E.call g [x]) s z)
/-- A TreeBuilder gets None in place of the tag, and the name is not looked at. -/
def EndHandlerLaw (f : XIO ω → Parser → List Nat → H ω) : Prop := ∀ E p tag, Unless (f E p tag) fun s z =>
  (E.isBuilder p.target = true → Calls (handleEnd E.toBIO p.target E.none) s z) ∧ (E.isBuilder p.target = false → Method p.end_ s z fun g => Next (universal E tag) s z fun x s => Calls (E.call g [x]) s z)
/-- A missing prefix or uri is ''. A TreeBuilder is called only if it reports the event. -/
def StartNsHandlerLaw (f : XIO ω → Parser → Option (List Nat) → Option (List Nat) → H ω) : Prop := ∀ E p pfx uri, ∀ a b, (pfx = none → a = []) → (∀ t, pfx = some t → a = t) → (uri = none → b = []) → (∀ t, uri = some t → b = t) → Unless (f E p pfx uri) fun s z =>
  (E.isBuilder p.target = true → ((s.bld p.target).eventsAppend = none ∨ (s.bld p.target).startNsEvent = none → z = (none, s)) ∧
    ((s.bld p.target).eventsAppend ≠ none → (s.bld p.target).startNsEvent ≠ none → Next (E.decode a) s z fun x s => Next (E.decode b) s z fun y s => Calls (handleStartNs E.toBIO p.target x y) s z)) ∧
  (E.isBuilder p.target = false → Method p.startNs s z fun g => Next (E.decode a) s z fun x s => Next (E.decode b) s z fun y s => Calls (E.call g [x, y]) s z)
/-- A TreeBuilder gets None in place of the prefix. -/
def EndNsHandlerLaw (f : XIO ω → Parser → Option (List Nat) → H ω) : Prop := ∀ E p pfx, ∀ a, (pfx = none → a = []) → (∀ t, pfx = some t → a = t) → Unless (f E p pfx) fun s z =>
  (E.isBuilder p.target = true → ((s.bld p.target).eventsAppend = none ∨ (s.bld p.target).endNsEvent = none → z = (none, s)) ∧
    ((s.bld p.target).eventsAppend ≠ none → (s.bld p.target).endNsEvent ≠ none → Calls (handleEndNs E.toBIO p.target E.none) s z)) ∧
  (E.isBuilder p.target = false → Method p.endNs s z fun g => Next (E.decode a) s z fun x s => Calls (E.call g [x]) s z)
/-- A TreeBuilder always gets the comment, also if it neither inserts nor reports it. -/
def CommentHandlerLaw (f : XIO ω → Parser → List Nat → H ω) : Prop := ∀ E p text, Unless (f E p text) fun s z =>
  (E.isBuilder p.target = true → Next (E.decode text) s z fun x s => Calls (handleComment E.toBIO p.target x) s z) ∧ (E.isBuilder p.target = false → Method p.comment s z fun g => Next (E.decode text) s z fun x s => Calls (E.call g [x]) s z)
/-- A name that may be missing: None then -/
def NameOrNone (E : XIO ω) (t : Option (List Nat)) (s : S ω) (z : Option Exc × S ω) (k : Obj → S ω → Prop) : Prop := (t = none → k E.none s) ∧ ∀ n, t = some n → Next (universal E n) s z k
/-- The three names, the system id before the public id; the method `doctype` of the target gets the public id before the system id. Without this method there is a RuntimeWarning if the parser has an attribute `doctype`, which is not called. -/
def DoctypeHandlerLaw (f : XIO ω → Parser → List Nat → Option (List Nat) → Option (List Nat) → H ω) : Prop := ∀ E p name sysid pubid, Unless (f E p name sysid pubid) fun s z =>
  Next (universal E name) s z fun n s => NameOrNone E sysid s z fun y s => NameOrNone E pubid s z fun q s =>
    (∀ g, p.doctype = some g → Calls (E.call g [n, q, y]) s z) ∧
    (p.doctype = none → Next E.hasDoctype s z fun b s => (b = false → z = (none, s)) ∧
      (b = true → Calls (E.warn "RuntimeWarning" "The doctype() method of XMLParser is ignored.  Define doctype() method on the TreeBuilder target." 1) s z))
/-- A TreeBuilder is called only if it reports or inserts processing instructions: else also its data is not given away. -/
def PiHandlerLaw (f : XIO ω → Parser → List Nat → List Nat → H ω) : Prop := ∀ E p target data, Unless (f E p target data) fun s z => let b := s.bld p.target
  (E.isBuilder p.target = true → ((b.eventsAppend = none ∨ b.piEvent = none) → b.insertPis = false → z = (none, s)) ∧
    ((b.eventsAppend ≠ none ∧ b.piEvent ≠ none) ∨ b.insertPis = true → Next (E.decode target) s z fun x s => Next (E.decode data) s z fun y s => Calls (handlePi E.toBIO p.target x y) s z)) ∧
  (E.isBuilder p.target = false → Method p.pi s z fun g => Next (E.decode target) s z fun x s => Next (E.decode data) s z fun y s => Calls (E.call g [x, y]) s z)

/-! Proofs -/
theorem next_of {m : M ω α} {k : α → M ω Unit} {s : S ω} {z : Option Exc × S ω} {P : α → S ω → Prop} (hz : z = handler (m >>= k) none s) (H : ∀ a s', z = handler (k a) none s' → P a s') : Next m s z P := by
  simp only [Next]
  simp only [handler, bind_run] at hz
  revert hz; rcases m s with ⟨_ | a, s'⟩
  · exact id
  · exact H a s'
theorem calls_of {m : M ω α} {s : S ω} {z : Option Exc × S ω} (hz : z = handler (m >>= fun _ => pure ()) none s) : Calls m s z := next_of hz fun _ _ h => h
theorem calls_unit {m : M ω Unit} {s : S ω} {z : Option Exc × S ω} (hz : z = handler m none s) : Calls m s z := by
  refine next_of (k := fun _ => pure ()) ?_ fun _ _ h => h
  rw [hz]; simp only [handler, bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem assoc (m : M ω α) (f : α → M ω β) {γ : Type} (g : β → M ω γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem pure_then (a : α) (f : α → M ω β) : (pure a >>= f : M ω β) = f a := rfl
theorem unless_of {m : M ω Unit} {P : S ω → Option Exc × S ω → Prop} (h : ∀ s, P s (handler m none s)) : Unless (handler m) P := ⟨fun _ _ => rfl, h⟩
theorem universal_law : UniversalLaw (ω := ω) universal := by
  intro E name s z
  refine ⟨fun v h => by simp [z, universal, h], fun h text h1 h2 => ?_⟩
  have : text = if name.contains 125 = true then 123 :: name else name := by
    by_cases g : 125 ∈ name
    · rw [h1 g, if_pos (List.contains_iff_mem.2 g)]
    · rw [h2 g, if_neg fun x => g (List.contains_iff_mem.1 x)]
  subst this
  refine then_of (k := fun v => do modify fun s => { s with w := E.setNames ((name, v) :: E.names s.w) s.w }; return v) ?_ fun _ _ h => h.trans rfl
  simp only [z, universal, bind_run, now_run, h]
theorem setError_law : SetErrorLaw (ω := ω) setError := by
  intro E code line column message s t h1 h2 z
  cases message with
  | some m => cases h1 m rfl; exact then_of rfl fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => h
  | none => cases h2 rfl; exact then_of rfl fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => then_of h fun _ _ h => h
theorem undefinedEntity_eq (data : List Nat) : undefinedEntity data = [117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 101, 110, 116, 105, 116, 121, 32] ++ data.take 100 := by
  unfold undefinedEntity; congr 1; decide +kernel
theorem default_law : DefaultLaw (ω := ω) defaultHandler := by
  intro E p data
  refine ⟨fun h e s => by simp only [defaultHandler, if_pos h], fun name last h => ?_⟩
  have h1 : ¬(data.length < 2 ∨ data.head? ≠ some 38) := by subst h; simp
  have h2 : (data.drop 1).take (data.length - 2) = name := by subst h; simp
  have : defaultHandler E p data = handler (defaultBody E p data) := by funext e s; simp only [defaultHandler, if_neg h1]
  rw [this, ← undefinedEntity_eq, ← h2]
  refine unless_of fun s => next_of rfl fun key s h => next_of h fun v s h => ⟨fun value g => ?_, fun g => ?_⟩
  · subst g
    refine ⟨fun b => calls_of (by rw [h]; simp only [if_pos b]), fun b => ⟨fun g => ?_, fun x g => calls_of ?_⟩⟩
    · rw [h]; simp only [b, g, Bool.false_eq_true, if_false]; rfl
    · rw [h]; simp only [b, g, Bool.false_eq_true, if_false]
  · subst g; exact calls_unit (by rw [h]; rfl)
theorem attributes_run {E : XIO ω} {d : Obj} {z : Option Exc × S ω} {P : S ω → Prop} {k : Unit → M ω Unit} (H : ∀ s, z = handler (k ()) none s → P s) :
    ∀ (l : List (List Nat × List Nat)) (s : S ω), z = handler (attrLoop E d l >>= k) none s → Attributes E d z P l s
  | [], s, h => H s h
  | (n, v) :: l, s, h => by
    simp only [attrLoop, assoc] at h
    exact next_of h fun _ _ h => next_of h fun _ _ h => next_of h fun _ s h => attributes_run H l s h
theorem startHandler_law : StartHandlerLaw (ω := ω) startHandler := by
  intro E p tag attrs
  refine unless_of fun s => ?_
  generalize hz : handler _ none s = z
  refine next_of hz.symm fun tag s h => ?_
  have go : ∀ (a : Option Obj) (s : S ω) {z : Option Exc × S ω}, z = handler (if E.isBuilder p.target = true then do let _ ← handleStart E.toBIO p.target tag a; return ()
      else match p.start with
        | some g => do
          let d ← match a with | some d => pure d | none => E.newDict
          let _ ← E.call g [tag, d]; return ()
        | none => return ()) none s → (E.isBuilder p.target = true → Calls (handleStart E.toBIO p.target tag a) s z) ∧
    (E.isBuilder p.target = false → Method p.start s z fun g => (∀ d, a = some d → Calls (E.call g [tag, d]) s z) ∧ (a = none → Next E.newDict s z fun d s => Calls (E.call g [tag, d]) s z)) := by
    intro a s z h
    refine ⟨fun b => calls_of (by rw [h, if_pos b]), fun b => ?_⟩
    rw [if_neg (by simp [b])] at h
    refine ⟨fun g => by rw [h, g]; rfl, fun x g => ⟨fun d e => ?_, fun e => ?_⟩⟩
    · subst e; rw [g] at h; exact calls_of h
    · subst e; rw [g] at h; exact next_of h fun _ _ h => calls_of h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e; exact go none s h
  · simp only [attributes, if_neg e, assoc] at h
    exact next_of h fun d s h => attributes_run (fun s h => go (some d) s h) attrs s h
/-- A handler that has a TreeBuilder or a method -/
theorem either {b : Bool} {g : Option Obj} {m : M ω Unit} {k : Obj → M ω Unit} {s : S ω} {z : Option Exc × S ω} {P : Prop} {Q : Obj → Prop}
    (h : z = handler (if b = true then m else match g with | some x => k x | none => pure ()) none s) (h1 : z = handler m none s → P) (h2 : ∀ x, z = handler (k x) none s → Q x) :
    (b = true → P) ∧ (b = false → Method g s z Q) := by
  refine ⟨fun e => h1 (by rw [h, if_pos e]), fun e => ?_⟩
  rw [if_neg (by simp [e])] at h
  exact ⟨fun g => by subst g; exact h, fun x g => by subst g; exact h2 x h⟩
theorem dataHandler_law : DataHandlerLaw (ω := ω) dataHandler := fun _ _ _ => unless_of fun _ => next_of rfl fun _ _ h => either h calls_of fun _ => calls_of
theorem endHandler_law : EndHandlerLaw (ω := ω) endHandler := fun _ _ _ => unless_of fun _ => either rfl calls_of fun _ h => next_of h fun _ _ => calls_of
theorem commentHandler_law : CommentHandlerLaw (ω := ω) commentHandler := fun _ _ _ => unless_of fun _ => either rfl (fun h => next_of h fun _ _ => calls_of) fun _ h => next_of h fun _ _ => calls_of
theorem getD_eq {t : Option (List Nat)} {a : List Nat} (h1 : t = none → a = []) (h2 : ∀ x, t = some x → a = x) : t.getD [] = a := by cases t <;> simp_all
theorem cond {m : M ω Unit} {f : S ω → Builder} {c : Builder → Prop} [∀ b, Decidable (c b)] {s : S ω} {z : Option Exc × S ω}
    (h : z = handler (do let b ← now f; if c b then m) none s) : (c (f s) → z = handler m none s) ∧ (¬c (f s) → z = (none, s)) := by
  rw [h]; simp only [handler, bind_run, now_run]
  exact ⟨fun g => by rw [if_pos g], fun g => by rw [if_neg g]; rfl⟩
theorem startNsHandler_law : StartNsHandlerLaw (ω := ω) startNsHandler := by
  intro E p pfx uri a b h1 h2 h3 h4
  simp only [startNsHandler, getD_eq h1 h2, getD_eq h3 h4]
  refine unless_of fun s => either rfl (fun h => ?_) fun _ h => next_of h fun _ _ h => next_of h fun _ _ => calls_of
  have h := cond (c := fun b => b.eventsAppend.isSome = true ∧ b.startNsEvent.isSome = true) h
  refine ⟨fun g => h.2 ?_, fun g1 g2 => next_of (h.1 ⟨Option.isSome_iff_ne_none.2 g1, Option.isSome_iff_ne_none.2 g2⟩) fun _ _ h => next_of h fun _ _ => calls_of⟩
  rintro ⟨x, y⟩; rcases g with g | g <;> simp [g] at x y
theorem endNsHandler_law : EndNsHandlerLaw (ω := ω) endNsHandler := by
  intro E p pfx a h1 h2
  simp only [endNsHandler, getD_eq h1 h2]
  refine unless_of fun s => either rfl (fun h => ?_) fun _ h => next_of h fun _ _ => calls_of
  have h := cond (c := fun b => b.eventsAppend.isSome = true ∧ b.endNsEvent.isSome = true) h
  refine ⟨fun g => h.2 ?_, fun g1 g2 => calls_of (h.1 ⟨Option.isSome_iff_ne_none.2 g1, Option.isSome_iff_ne_none.2 g2⟩)⟩
  rintro ⟨x, y⟩; rcases g with g | g <;> simp [g] at x y
theorem piHandler_law : PiHandlerLaw (ω := ω) piHandler := by
  intro E p target data
  refine unless_of fun s => either rfl (fun h => ?_) fun _ h => next_of h fun _ _ h => next_of h fun _ _ => calls_of
  have h := cond (c := fun b => (b.eventsAppend.isSome = true ∧ b.piEvent.isSome = true) ∨ b.insertPis = true) h
  refine ⟨fun g1 g2 => h.2 ?_, fun g => next_of (h.1 ?_) fun _ _ h => next_of h fun _ _ => calls_of⟩
  · rintro (⟨x, y⟩ | x)
    · rcases g1 with g | g <;> simp [g] at x y
    · simp [g2] at x
  · rcases g with ⟨x, y⟩ | x
    · exact .inl ⟨Option.isSome_iff_ne_none.2 x, Option.isSome_iff_ne_none.2 y⟩
    · exact .inr x
theorem orNone_of {E : XIO ω} {t : Option (List Nat)} {k : Obj → M ω Unit} {s : S ω} {z : Option Exc × S ω} {P : Obj → S ω → Prop} (h : z = handler (orNone E t >>= k) none s) (H : ∀ a s', z = handler (k a) none s' → P a s') : NameOrNone E t s z P :=
  ⟨fun e => by subst e; exact H _ _ h, fun n e => by subst e; exact next_of h H⟩
theorem doctypeHandler_law : DoctypeHandlerLaw (ω := ω) doctypeHandler := by
  intro E p name sysid pubid
  refine unless_of fun s => ?_
  generalize hz : handler _ none s = z
  refine next_of hz.symm fun n s h => orNone_of h fun y s h => orNone_of h fun q s h => ⟨fun g e => ?_, fun e => ?_⟩
  · rw [e] at h; exact calls_of h
  · rw [e] at h
    refine next_of h fun b s h => ⟨fun e => ?_, fun e => ?_⟩
    · subst e; exact h
    · subst e; exact calls_unit h
end PyLean.TextLibs.EtC
