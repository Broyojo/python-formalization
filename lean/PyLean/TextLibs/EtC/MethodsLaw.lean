import PyLean.TextLibs.EtC.Methods
import PyLean.TextLibs.EtC.MakeLaw

/-! The laws of `Methods.lean`. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω β : Type}

/-- The children of an element now -/
abbrev kids (s : S ω) (a : Obj) : List Obj := ((s.get a).extra.map (·.children)).getD []
/-- The dict of the attributes, if there is one -/
abbrev dictOf (s : S ω) (a : Obj) : Option Obj := (s.get a).extra.bind (·.attrib)

/-- No children, no attributes, text and tail None; the tag stays. The old dict is let go, not emptied. -/
def ClearLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, f E self s = (.ok E.none, s.put self { s.get self with text := noText E, tail := noText E, extra := none })
/-- A new element of the type Element itself: the same tag, the same dict object (none for an exact dict without a pair), the same text and tail, with the flag of a list that is still to be joined, and the same children in a new array. -/
def CopyLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, let me := s.get self
  let New (x : Option Extra) := f E self s = (.ok s.next, s.add ⟨E.elementType, me.tag, me.text, me.tail, x⟩)
  (me.extra = none → New none) ∧
  ∀ x, me.extra = some x → x.children.length < 2 ^ 59 → ∀ a y, (∀ d, x.attrib = some d → Given E d s.w none a) → (x.attrib = none → a = none) → Room (a.getD (block none)) x.children.length y → New (some { y with children := x.children })
/-- `deepcopy(object, memo)`: None and an exact str are the answer themselves. Of an object that nobody else holds, an exact dict of exact str only is copied at once, and an element of the type Element itself goes to `__deepcopy__`, whose memo is not asked first. All else goes to `copy.deepcopy(object, memo)`. -/
def DeepcopyOfLaw (f : IO ω → (Obj → Obj → M ω Obj) → Obj → Obj → M ω Obj) : Prop := ∀ E whole x memo s, let z := f E whole x memo s
  let General := (∀ g, E.deepcopy = some g → z = E.call g [x, memo] s) ∧ (E.deepcopy = none → z = (.error (.py (.named "RuntimeError" "deepcopy helper not found")), s))
  (x = E.none ∨ E.isStrExact x = true → z = (.ok x, s)) ∧
  (x ≠ E.none → E.isStrExact x = false →
    (E.unique x s = false → General) ∧
    (E.unique x s = true →
      (E.isDictExact x = true → ((∀ kv ∈ E.dictAt x s.w, E.isStrExact kv.1 = true ∧ E.isStrExact kv.2 = true) → z = E.copyDict x s) ∧ ((∃ kv ∈ E.dictAt x s.w, E.isStrExact kv.1 = false ∨ E.isStrExact kv.2 = false) → General)) ∧
      (E.isDictExact x = false → (isElemExact E x s = true → z = whole x memo s) ∧ (isElemExact E x s = false → General))))
/-- One run over the children of `self` from the place `i` on, each copied by `dc`. The list of the children and its length are looked at anew before each one. `out` is the copies, or the exception; `n` is the number of places that the new element has. If the length has changed after a copy, it gets places for that length. If its array was in the block and has to move for them, the copies made before are lost in C: `lost` says so, and the model makes no claim about what comes after it. -/
inductive Copies (E : IO ω) (dc : Obj → Obj → M ω Obj) (self element memo : Obj) : Nat → Nat → S ω → Except Exc (List Obj) × S ω → Prop
  | stop {i n s} : (kids s self)[i]? = none → Copies E dc self element memo i n s (.ok [], s)
  | raises {i n s c e s'} : (kids s self)[i]? = some c → dc c memo s = (.error e, s') → Copies E dc self element memo i n s (.error e, s')
  | wrong {i n s c x s'} : (kids s self)[i]? = some c → dc c memo s = (.ok x, s') → isElem x s' = false → Copies E dc self element memo i n s (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName x) ++ "\"")), s')
  | same {i n s c x s' r} : (kids s self)[i]? = some c → dc c memo s = (.ok x, s') → isElem x s' = true → ((s'.get self).extra = none ∨ (kids s' self).length = n) →
      Copies E dc self element memo (i + 1) n s' r → Copies E dc self element memo i n s (r.1.map (x :: ·), r.2)
  | other {i n s c x s' s'' r} : (kids s self)[i]? = some c → dc c memo s = (.ok x, s') → isElem x s' = true → (s'.get self).extra ≠ none → (kids s' self).length ≠ n →
      resize element (kids s' self).length s' = (.ok (), s'') → (i = 0 ∨ ∀ y, (s'.get element).extra = some y → y.inline = false ∨ (kids s' self).length ≤ y.allocated) → Copies E dc self element memo (i + 1) (kids s' self).length s'' r → Copies E dc self element memo i n s (r.1.map (x :: ·), r.2)
  | lost {i n s c x s' s'' y} : (kids s self)[i]? = some c → dc c memo s = (.ok x, s') → isElem x s' = true → (s'.get self).extra ≠ none → (kids s' self).length ≠ n →
      resize element (kids s' self).length s' = (.ok (), s'') → i ≠ 0 → (s'.get element).extra = some y → y.inline = true → y.allocated < (kids s' self).length → Copies E dc self element memo i n s (.error undefinedC, s'')
/-- What a loop with enough turns gives -/
def Ends (f : Nat → Except Exc β × S ω) (z : Except Exc β × S ω) : Prop := ∃ m, ∀ n, m ≤ n → f n = z
/-- The end of `__deepcopy__`: `memo[id(self)]` is set to the new element `a`, which is the answer. -/
def Remember (E : IO ω) (self memo a : Obj) (s : S ω) (y : Except Exc Obj × S ω) : Prop := Then (E.idOf self) s y fun i s => Then (E.dictSet memo i a) s y fun _ s => y = (.ok a, s)
/-- What `__deepcopy__(memo)` does when it has the copies `tag` and `attrib`: the new element, which has the type Element itself; then the text and the tail go to `dc`, each read from `self` when its turn comes. A list that is still to be joined is copied as a list, and the flag is read after the copy. Then the children, and the new element gets them all at the end. -/
def DeepRest (E : IO ω) (dc : Obj → Obj → M ω Obj) (self memo tag : Obj) (attrib : Option Obj) (s : S ω) (y : Except Exc Obj × S ω) : Prop :=
  Then (newElement E tag attrib) s y fun a s =>
    Then (dc (s.get self).text.obj memo) s y fun t s' =>
      let s := s'.put a { s'.get a with text := ⟨t, (s'.get self).text.joined⟩ }
      Then (dc (s.get self).tail.obj memo) s y fun t s' =>
        let s := s'.put a { s'.get a with tail := ⟨t, (s'.get self).tail.joined⟩ }
        ((s.get self).extra = none → Remember E self memo a s y) ∧
        ((s.get self).extra ≠ none → Then (resize a (kids s self).length) s y fun _ s' => ∃ r, Copies E dc self a memo 0 (kids s self).length s' r ∧
          (∀ e, r.1 = .error e → y = (.error e, r.2)) ∧ ∀ l, r.1 = .ok l → Remember E self memo a (r.2.put a { r.2.get a with extra := (r.2.get a).extra.map fun x => { x with children := l } }) y)
/-- What `__deepcopy__(memo)` does between the two calls that count the depth: the tag, and then the dict if there is one now, go to `dc`; then `DeepRest`. -/
def DeepBody (E : IO ω) (dc : Obj → Obj → M ω Obj) (self memo : Obj) (s : S ω) (y : Except Exc Obj × S ω) : Prop :=
  Then (dc (s.get self).tag memo) s y fun tag s =>
    (dictOf s self = none → DeepRest E dc self memo tag none s y) ∧ ∀ d, dictOf s self = some d → Then (dc d memo) s y fun d s => DeepRest E dc self memo tag (some d) s y
/-- `__deepcopy__(memo)`: the depth is counted first, which may raise, and is given back after each outcome. For each finite run. -/
def DeepcopyLaw (f : IO ω → (Obj → Obj → M ω Obj) → Nat → Obj → Obj → M ω Obj) : Prop := ∀ E dc self memo s z,
  (Then (E.enter " in Element.__deepcopy__") s z fun _ s => ∃ y, DeepBody E dc self memo s y ∧ z = (y.1, E.leave y.2)) → Ends (fun n => f E dc n self memo s) z
/-- 64 bytes for a block, and 8 for each place of an array of its own -/
def SizeOfLaw (f : IO ω → Obj → M ω Nat) : Prop := ∀ E self s, let b := E.basicSize (s.get self).ty
  ((s.get self).extra = none → f E self s = (.ok b, s)) ∧
  ∀ x, (s.get self).extra = some x → (x.inline = true → f E self s = (.ok (b + 64), s)) ∧ (x.inline = false → f E self s = (.ok (b + 64 + 8 * x.allocated), s))
/-- A new dict with five keys in this order: the tag, a new list of the children, the dict of the attributes itself (a new empty one if there is none, which the element does not keep), text and tail; a list that is still to be joined is there as a list. -/
def GetStateLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, let z := f E self s
  Then (E.newList (kids s self)) s z fun l s =>
    let End (d : Obj) (s : S ω) := z = E.buildDict [("tag", (s.get self).tag), ("_children", l), ("attrib", d), ("text", (s.get self).text.obj), ("tail", (s.get self).tail.obj)] s
    (∀ d, dictOf s self = some d → End d s) ∧ (dictOf s self = none → Then E.newDict s z End)
/-- Only an exact dict is a state; it goes on as it is. For all else the repr of the object, cut after 200 characters, is in the message. -/
def SetStateLaw (f : IO ω → (Obj → Obj → M ω Obj) → Obj → Obj → M ω Obj) : Prop := ∀ E go self state s,
  (E.isDictExact state = true → f E go self state s = go self state s) ∧
  (E.isDictExact state = false → Then (E.repr state) s (f E go self state s) fun r s' =>
    f E go self state s = (.error (typeError ("Don't know how to unpickle \"" ++ String.ofList (r.toList.take 200) ++ "\" as an Element")), s'))
/-- `l` has one of the letters `/ * [ @ .` at a place where the last brace before it, if there is one, is `}`. -/
def OpenPath (l : List Nat) : Prop := ∃ a c b, l = a ++ c :: b ∧ c ∈ [47, 42, 91, 64, 46] ∧ ∀ u v, a = u ++ 123 :: v → 125 ∈ v
/-- A str or bytes object is a path if it begins with `{}` or `{*}`, where `{}` alone does not count, or if a letter of a path is outside of braces. Any other object is a path. -/
def CheckpathLaw (f : IO ω → Obj → Bool) : Prop := ∀ E x, let l := E.chars x
  (E.isStr x = false → E.isBytes x = false → f E x = true) ∧
  (E.isStr x = true ∨ E.isBytes x = true → (f E x = true ↔ ((∃ c r, l = 123 :: 125 :: c :: r) ∨ (∃ r, l = 123 :: 42 :: 125 :: r) ∨ OpenPath l)))
/-- One run over the children of `self` from the place `i` on, up to the first one whose tag is equal to `path`. The list of the children is looked at anew before each one, and `==` may change it. -/
inductive Scan (E : IO ω) (self path : Obj) : Nat → S ω → Except Exc (Option Obj) × S ω → Prop
  | stop {i s} : (kids s self)[i]? = none → Scan E self path i s (.ok none, s)
  | raises {i s c e s'} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.error e, s') → Scan E self path i s (.error e, s')
  | found {i s c s'} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.ok true, s') → Scan E self path i s (.ok (some c), s')
  | next {i s c s' r} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.ok false, s') → Scan E self path (i + 1) s' r → Scan E self path i s r
/-- The same to the end, where each such child is appended to the list `out` -/
inductive ScanAll (E : IO ω) (self path out : Obj) : Nat → S ω → Except Exc Unit × S ω → Prop
  | stop {i s} : (kids s self)[i]? = none → ScanAll E self path out i s (.ok (), s)
  | raises {i s c e s'} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.error e, s') → ScanAll E self path out i s (.error e, s')
  | full {i s c s' e s''} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.ok true, s') → E.append out c s' = (.error e, s'') → ScanAll E self path out i s (.error e, s'')
  | found {i s c s' s'' r} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.ok true, s') → E.append out c s' = (.ok (), s'') → ScanAll E self path out (i + 1) s'' r → ScanAll E self path out i s r
  | next {i s c s' r} : (kids s self)[i]? = some c → E.eq (s.get c).tag path s = (.ok false, s') → ScanAll E self path out (i + 1) s' r → ScanAll E self path out i s r
/-- `find(path, namespaces=None)`: `ElementPath.find(self, path, namespaces)` for a path or with namespaces; else the first child with this tag, the object itself, or None. -/
def FindLaw (f : IO ω → Nat → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self path s,
  (∀ n ns, ns ≠ E.none → f E n self path (some ns) s = E.path "find" [self, path, ns] s) ∧
  ∀ ns, ns = none ∨ ns = some E.none →
    (checkpath E path = true → ∀ n, f E n self path ns s = E.path "find" [self, path, E.none] s) ∧
    (checkpath E path = false → ∀ r, Scan E self path 0 s r → Ends (fun n => f E n self path ns s) (r.1.map (·.getD E.none), r.2))
/-- `findtext(path, default=None, namespaces=None)`: the text of that child as `getText` gives it, but '' for None; without such a child the default object itself. -/
def FindtextLaw (f : IO ω → Nat → Obj → Obj → Option Obj → Option Obj → M ω Obj) : Prop := ∀ E self path dflt s, let d := dflt.getD E.none
  (∀ n ns, ns ≠ E.none → f E n self path dflt (some ns) s = E.path "findtext" [self, path, d, ns] s) ∧
  ∀ ns, ns = none ∨ ns = some E.none →
    (checkpath E path = true → ∀ n, f E n self path dflt ns s = E.path "findtext" [self, path, d, E.none] s) ∧
    (checkpath E path = false → ∀ r, Scan E self path 0 s r →
      (∀ e, r.1 = .error e → Ends (fun n => f E n self path dflt ns s) (.error e, r.2)) ∧
      (r.1 = .ok none → Ends (fun n => f E n self path dflt ns s) (.ok d, r.2)) ∧
      ∀ c, r.1 = .ok (some c) → ∀ z, (Then (getText E c) r.2 z fun t s => z = (.ok (if t = E.none then E.emptyStr else t), s)) → Ends (fun n => f E n self path dflt ns s) z)
/-- `findall(path, namespaces=None)`: a new list of all children with this tag, in order. -/
def FindallLaw (f : IO ω → Nat → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self path s,
  (∀ n ns, ns ≠ E.none → f E n self path (some ns) s = E.path "findall" [self, path, ns] s) ∧
  ∀ ns, ns = none ∨ ns = some E.none →
    (checkpath E path = true → ∀ n, f E n self path ns s = E.path "findall" [self, path, E.none] s) ∧
    (checkpath E path = false → (∀ e s', E.newList [] s = (.error e, s') → ∀ n, f E n self path ns s = (.error e, s')) ∧
      ∀ out s', E.newList [] s = (.ok out, s') → ∀ r, ScanAll E self path out 0 s' r → Ends (fun n => f E n self path ns s) (r.1.map fun _ => out, r.2))
/-- Always `ElementPath.iterfind(self, path, namespaces)`, whatever the path is -/
def IterfindLaw (f : IO ω → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self path s,
  f E self path none s = E.path "iterfind" [self, path, E.none] s ∧ ∀ ns, f E self path (some ns) s = E.path "iterfind" [self, path, ns] s
/-- `get(key, default=None)`: the value in the dict, else the default object itself. Without a dict the key is not looked at, so that a list as key is no error. -/
def GetKeyLaw (f : IO ω → Obj → Obj → Option Obj → M ω Obj) : Prop := ∀ E self key s,
  let Is (dflt : Option Obj) (d : Obj) := let z := f E self key dflt s
    (dictOf s self = none → z = (.ok d, s)) ∧ ∀ a, dictOf s self = some a → Then (E.dictGet a key) s z fun v s' => (v = none → z = (.ok d, s')) ∧ ∀ v', v = some v' → z = (.ok v', s')
  Is none E.none ∧ ∀ d, Is (some d) d
/-- A new iterator over `self`, before its first element, with room for 8 parents. `iter()`, `iter(None)`, `iter('*')` and `iter(b'*')` are for all tags; any other object is kept as the tag that is looked for. -/
def IterLaw (f : IO ω → Obj → Option Obj → M ω Obj) : Prop := ∀ E self s, let New (tag : Obj) : Except Exc Obj × S ω := (.ok s.next, s.addIter ⟨[], 8, some self, tag, false⟩)
  f E self none s = f E self (some E.none) s ∧ ∀ t,
    ((E.isStr t = true ∨ E.isBytes t = true) ∧ E.chars t = [42] → f E self (some t) s = New E.none) ∧
    ((E.isStr t = false ∧ E.isBytes t = false) ∨ E.chars t ≠ [42] → f E self (some t) s = New t)
def ItertextLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, f E self s = (.ok s.next, s.addIter ⟨[], 8, some self, E.none, true⟩)
def CreateIterLaw (f : Obj → Obj → Bool → M ω Obj) : Prop := ∀ self tag g s, f self tag g s = (.ok s.next, s.addIter ⟨[], 8, some self, tag, g⟩)
/-- The DeprecationWarning comes first, and may raise or change the element; then the answer is whether there are children. -/
def BoolLaw (f : IO ω → Obj → M ω Bool) : Prop := ∀ E self s,
  Then (E.warn "DeprecationWarning" "Testing an element's truth value will always return True in future versions.  Use specific 'len(elem)' or 'elem is not None' test instead." 1) s (f E self s) fun _ s' =>
    (kids s' self = [] → f E self s = (.ok false, s')) ∧ (kids s' self ≠ [] → f E self s = (.ok true, s'))
/-- A new list of the keys, or a new empty list -/
def KeysLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, (∀ d, dictOf s self = some d → f E self s = E.dictKeys d s) ∧ (dictOf s self = none → f E self s = E.newList [] s)
def ItemsLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, (∀ d, dictOf s self = some d → f E self s = E.dictItems d s) ∧ (dictOf s self = none → f E self s = E.newList [] s)
def LengthLaw (f : Obj → M ω Nat) : Prop := ∀ self s, f self s = (.ok (kids s self).length, s)
/-- `makeelement(tag, attrib)`: a new element of the type Element itself, whatever the type of `self` is, with a copy of the dict; `self` is not looked at and does not change. -/
def MakeElementLaw (f : IO ω → Obj → Obj → Obj → M ω Obj) : Prop := ∀ E self tag d s,
  Then (E.copyDict d) s (f E self tag d s) fun c s' => ∀ x, Given E c s'.w none x → f E self tag d s = (.ok s'.next, s'.add ⟨E.elementType, tag, noText E, noText E, x⟩)
/-- `<Element 'tag' at 0x...>`, always with the name Element. While the repr of the tag runs, a repr of the same element is a RuntimeError with the name of its type; after it, also after an exception, that is over. After `tp_clear` there is no tag. -/
def ReprLaw (f : IO ω → Obj → Bool → M ω Obj) : Prop := ∀ E self s,
  f E self true s = E.newStr ("<Element at " ++ E.address self ++ ">") s ∧
  (self ∈ s.reprs → f E self false s = (.error (.py (.named "RuntimeError" ("reentrant call inside " ++ E.nameOfType (s.get self).ty ++ ".__repr__"))), s)) ∧
  (self ∉ s.reprs → let gone (s : S ω) : S ω := { s with reprs := s.reprs.erase self }
    (∀ e s', E.repr (s.get self).tag { s with reprs := self :: s.reprs } = (.error e, s') → f E self false s = (.error e, gone s')) ∧
    ∀ r s', E.repr (s.get self).tag { s with reprs := self :: s.reprs } = (.ok r, s') →
      let z := E.newStr ("<Element " ++ r ++ " at " ++ E.address self ++ ">") s'
      f E self false s = (z.1, gone z.2))
/-- `attrib[key] = value` on the dict of the element. An element without one gets a new dict first, and keeps it also if the key cannot be used. -/
def SetKeyLaw (f : IO ω → Obj → Obj → Obj → M ω Obj) : Prop := ∀ E self k v s, let z := f E self k v s
  let Set (d : Obj) (s : S ω) := Then (E.dictSet d k v) s z fun _ s => z = (.ok E.none, s)
  let New (s : S ω) := Then E.newDict s z fun d s' => ∀ y, (s'.get self).extra = some y → Set d (s'.put self { s'.get self with extra := some { y with attrib := some d } })
  (∀ d, dictOf s self = some d → Set d s) ∧ (∀ x, (s.get self).extra = some x → x.attrib = none → New s) ∧
  ((s.get self).extra = none → New (s.put self { s.get self with extra := some (block none) }))

theorem childAt_eq (s : S ω) (self : Obj) (i : Nat) : childAt self i s = (kids s self)[i]? := by
  unfold childAt kids; cases (s.get self).extra <;> simp
theorem count_eq (s : S ω) (self : Obj) : count self s = (kids s self).length := by
  unfold count kids; cases (s.get self).extra <;> simp
theorem clear_law : ClearLaw (ω := ω) clear := by
  intro E self s
  cases c : (s.get self).extra <;> simp [clear, clearExtra, c, setText, setTail]
theorem copy_law : CopyLaw (ω := ω) copy := by
  intro E self s me New
  refine ⟨fun h => ?_, fun x hx hs a y ha hn hy => ?_⟩
  · show copy E self s = _
    simp only [copy, bind_run, now_run, show (s.get self).extra = none from h, Option.bind_none, (newElement_law E _ s).1, setText, setTail, upd_run, get_add, put_add, pure_run]
    exact congrArg (fun x => (_, s.add x)) (by simp [me])
  · show copy E self s = _
    have hx : (s.get self).extra = some x := hx
    have made : newElement E (s.get self).tag x.attrib s = (.ok s.next, s.add ⟨E.elementType, (s.get self).tag, noText E, noText E, a⟩) := by
      cases c : x.attrib with
      | none => rw [hn c]; exact (newElement_law E _ s).1
      | some d => exact (newElement_law E _ s).2 d a (ha d c)
    have len : (a.getD (block none)).children.length = 0 := by
      cases c : x.attrib with
      | none => rw [hn c]; rfl
      | some d =>
        have := ha d c
        by_cases q : E.isDictExact d = true ∧ E.dictAt d s.w = []
        · rw [this.1 q.1 q.2]; rfl
        · rw [this.2 (by by_cases r : E.isDictExact d = true; exact .inr fun t => q ⟨r, t⟩; exact .inl (by simpa using r))]; rfl
    simp only [copy, bind_run, now_run, hx, Option.bind_some, made, setText, setTail, upd_run, get_add, put_add]
    rw [resize_put (x := a.getD (block none)) (by simp) (by omega) hy]
    simp [me]
theorem all_iff {E : IO ω} {l : List (Obj × Obj)} : (l.all fun kv => E.isStrExact kv.1 && E.isStrExact kv.2) = true ↔ ∀ kv ∈ l, E.isStrExact kv.1 = true ∧ E.isStrExact kv.2 = true := by simp [List.all_eq_true]
theorem deepcopyOf_law : DeepcopyOfLaw (ω := ω) deepcopyOf := by
  intro E whole x memo s z General
  have gen : deepcopyOf.general E x memo s = z → General := by
    intro h; refine ⟨fun g hg => ?_, fun hg => ?_⟩ <;> rw [← h] <;> simp [deepcopyOf.general, hg]
  refine ⟨fun h => by simp [z, deepcopyOf, h], fun a b => ⟨fun c => ?_, fun c => ⟨fun d => ⟨fun e => ?_, fun e => ?_⟩, fun d => ⟨fun e => ?_, fun e => ?_⟩⟩⟩⟩
  · exact gen (by simp [z, deepcopyOf, a, b, c])
  · have := all_iff.2 e; simp only [z, deepcopyOf, a, b, bind_run, now_run, ite_run, c, d, this]; simp [c, this]
  · have : (E.dictAt x s.w).all (fun kv => E.isStrExact kv.1 && E.isStrExact kv.2) = false := by
      rw [← Bool.not_eq_true, all_iff]; obtain ⟨kv, h, h'⟩ := e; intro q; have := q kv h; rcases h' with h' | h' <;> simp [h'] at this
    exact gen (by simp only [z, deepcopyOf, a, b, bind_run, now_run, ite_run, c, d, this]; simp [c, this])
  · simp [z, deepcopyOf, a, b, c, d, e]
  · exact gen (by simp [z, deepcopyOf, a, b, c, d, e])
theorem copies_run {E : IO ω} {dc} {self element memo : Obj} {i n s r} (h : Copies E dc self element memo i n s r) :
    ∃ m, ∀ k, m ≤ k → ∀ done, copyChildren E dc self element memo k i done n s = (r.1.map (done ++ ·), r.2) := by
  induction h with
  | stop h => exact ⟨1, fun k hk done => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [copyChildren, childAt_eq, h, Except.map]⟩
  | raises h a => exact ⟨1, fun k hk done => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [copyChildren, childAt_eq, h, a, Except.map]⟩
  | wrong h a b => exact ⟨1, fun k hk done => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [copyChildren, childAt_eq, h, a, b, raiseTypeError, Except.map, toString]⟩
  | @same i n s c x s' r h a b g _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun k hk done => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : ¬((s'.get self).extra.isSome = true ∧ n ≠ (kids s' self).length) := by
      rintro ⟨u, v⟩; rcases g with g | g
      · simp [g] at u
      · exact v g.symm
    simp only [copyChildren, bind_run, now_run, childAt_eq, h, a, b, ite_run, Bool.true_eq_false, if_false, count_eq, if_neg this, hm k (by omega)]
    cases r.1 <;> simp [Except.map]
  | @lost i n s c x s' s'' y h a b g g' q i0 hy h1 h2 =>
    refine ⟨1, fun k hk done => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : (s'.get self).extra.isSome = true ∧ n ≠ (kids s' self).length := ⟨Option.isSome_iff_ne_none.2 g, fun e => g' e.symm⟩
    simp only [copyChildren, bind_run, now_run, childAt_eq, h, a, b, ite_run, Bool.true_eq_false, if_false, count_eq, if_pos this, q, forgets, hy, Option.any_some, h1, h2]
    simp [Except.map, i0]
  | @other i n s c x s' s'' r h a b g g' q w _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun k hk done => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : (s'.get self).extra.isSome = true ∧ n ≠ (kids s' self).length := ⟨Option.isSome_iff_ne_none.2 g, fun e => g' e.symm⟩
    have keep : ¬(forgets element (kids s' self).length s' = true ∧ i ≠ 0) := by
      rintro ⟨u, v⟩
      rcases w with w | w
      · exact v w
      · unfold forgets at u
        cases hy : (s'.get element).extra with
        | none => simp [hy] at u
        | some y => rcases w y hy with w | w <;> simp [hy, w] at u; omega
    simp only [copyChildren, bind_run, now_run, childAt_eq, h, a, b, ite_run, Bool.true_eq_false, if_false, count_eq, if_pos this, q, if_neg keep, hm k (by omega)]
    cases r.1 <;> simp [Except.map]
theorem sizeOf_law : SizeOfLaw (ω := ω) sizeOf := by
  intro E self s b
  refine ⟨fun h => by simp [sizeOf, h, b], fun x h => ⟨fun a => by simp [sizeOf, h, a, b, sizeofExtra, staticChildren], fun a => by simp [sizeOf, h, a, b, sizeofExtra, staticChildren]; omega⟩⟩
theorem getState_law : GetStateLaw (ω := ω) getState := by
  intro E self s z
  simp only [z, getState, bind_run, now_run, Then]
  rcases E.newList _ s with ⟨_ | l, s1⟩
  · rfl
  · refine ⟨fun d h => by simp [show (s1.get self).extra.bind (·.attrib) = some d from h], fun h => ?_⟩
    simp only [show (s1.get self).extra.bind (·.attrib) = none from h]
    simp only [bind_run, now_run]
    rcases E.newDict s1 with ⟨_ | d, s2⟩ <;> rfl
theorem setState_law : SetStateLaw (ω := ω) setState := by
  intro E go self state s
  refine ⟨fun h => by simp [setState, h], fun h => ?_⟩
  simp only [setState, h, if_true, bind_run, Then]
  rcases E.repr state s with ⟨_ | r, s1⟩
  · rfl
  · simp [toString]
theorem remember_run {E : IO ω} {self memo a : Obj} {s : S ω} {y} (h : Remember E self memo a s y) :
    (do E.dictSet memo (← E.idOf self) a; return a : M ω Obj) s = y := by
  revert h; simp only [Remember, Then, bind_run]
  rcases E.idOf self s with ⟨_ | i, s1⟩
  · exact Eq.symm
  · simp only; rcases E.dictSet memo i a s1 with ⟨_ | u, s2⟩ <;> exact Eq.symm
theorem deepBody_run {E : IO ω} {dc} {self memo : Obj} {s : S ω} {y} (h : DeepBody E dc self memo s y) : Ends (fun n => deepcopyBody E dc n self memo s) y := by
  have dict : ∀ s1 tag attrib, DeepRest E dc self memo tag attrib s1 y →
      Ends (fun n => (do
        let element ← newElement E tag attrib
        let text ← dc (← now fun s => (s.get self).text.obj) memo
        let flag ← now fun s => (s.get self).text.joined
        setText element ⟨text, flag⟩
        let tail ← dc (← now fun s => (s.get self).tail.obj) memo
        let flag ← now fun s => (s.get self).tail.joined
        setTail element ⟨tail, flag⟩
        if (← now fun s => (s.get self).extra.isSome) = true then do
          let expected ← now (count self)
          resize element expected
          let done ← copyChildren E dc self element memo n 0 [] expected
          upd element fun e => { e with extra := e.extra.map fun y => { y with children := done } }
        E.dictSet memo (← E.idOf self) element
        return element : M ω Obj) s1) y := by
    intro s1 tag attrib h
    simp only [DeepRest, bind_run, now_run, setText, setTail, upd_run, ite_run, pure_run, count_eq, Then] at h ⊢
    revert h
    rcases newElement E tag attrib s1 with ⟨_ | a, s2⟩
    · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
    intro h
    simp only at h ⊢
    revert h
    rcases dc (s2.get self).text.obj memo s2 with ⟨_ | t, s3⟩
    · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
    intro h
    simp only at h ⊢
    generalize s3.put a _ = s4 at h ⊢
    revert h
    rcases dc (s4.get self).tail.obj memo s4 with ⟨_ | t, s5⟩
    · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
    intro h
    simp only at h ⊢
    generalize s5.put a _ = s6 at h ⊢
    cases c : (s6.get self).extra with
    | none =>
      refine ⟨0, fun _ _ => ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      exact remember_run (h.1 c)
    | some x =>
      have h := h.2 (by simp [c])
      simp only [Option.isSome_some, if_true]
      revert h
      rcases resize a (kids s6 self).length s6 with ⟨_ | u, s7⟩
      · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
      intro h
      simp only at h ⊢
      obtain ⟨⟨r1, r2⟩, hr, he, hl⟩ := h
      obtain ⟨m, hm⟩ := copies_run hr
      refine ⟨m, fun n hn => ?_⟩
      simp only [hm n hn]
      cases r1 with
      | error e => exact (he e rfl).symm
      | ok l => simpa [Except.map] using remember_run (hl l rfl)
  revert h
  simp only [DeepBody, deepcopyBody, bind_run, now_run, Then]
  rcases dc (s.get self).tag memo s with ⟨_ | tag, s1⟩
  · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
  · intro h
    simp only at h ⊢
    cases c : (s1.get self).extra.bind (·.attrib) with
    | none =>
      have h := dict _ _ _ (h.1 c)
      simpa only [bind_run, now_run, pure_run] using h
    | some d =>
      have h := h.2 d c
      simp only [bind_run, pure_run, Then] at h ⊢
      revert h
      rcases dc d memo s1 with ⟨_ | d', s2⟩
      · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
      intro h
      · have h := dict _ _ _ h
        simpa only [bind_run, now_run, pure_run] using h
theorem deepcopy_law : DeepcopyLaw (ω := ω) deepcopyImpl := by
  intro E dc self memo s z h
  have e : ∀ n, deepcopyImpl E dc n self memo s = match E.enter " in Element.__deepcopy__" s with
      | (.ok _, s) => ((deepcopyBody E dc n self memo s).1, E.leave (deepcopyBody E dc n self memo s).2)
      | (.error e, s) => (.error e, s) := by
    intro n; unfold deepcopyImpl; simp only [bind_run, after_run]; rcases E.enter _ s with ⟨_ | _, _⟩ <;> rfl
  simp only [Then] at h
  simp only [e]
  revert h
  rcases E.enter " in Element.__deepcopy__" s with ⟨_ | u, s1⟩
  · exact fun h => ⟨0, fun _ _ => Eq.symm h⟩
  intro h
  · obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨m, hm⟩ := deepBody_run hy
    exact ⟨m, fun n hn => by have := hm n hn; simp only at this ⊢; rw [this]⟩

/-! ### Paths -/
theorem pathLoop_iff (l : List Nat) : ∀ check, pathLoop check l = true ↔ ∃ a c b, l = a ++ c :: b ∧ c ∈ [47, 42, 91, 64, 46] ∧ (∀ u v, a = u ++ 123 :: v → 125 ∈ v) ∧ (check = false → 125 ∈ a) := by
  have pc : ∀ c, pathChar c = true ↔ c ∈ [47, 42, 91, 64, 46] := fun c => by simp [pathChar, or_assoc]
  induction l with
  | nil => intro check; simp [pathLoop]
  | cons x l ih =>
    intro check
    -- a place in the rest is a place in the whole, with `x` before it
    have step : ∀ P Q : List Nat → Prop, (∀ a, P (x :: a) ↔ Q a) → (x ∈ [47, 42, 91, 64, 46] → P [] → False) →
        ((∃ a c b, x :: l = a ++ c :: b ∧ c ∈ [47, 42, 91, 64, 46] ∧ P a) ↔ ∃ a c b, l = a ++ c :: b ∧ c ∈ [47, 42, 91, 64, 46] ∧ Q a) := by
      intro P Q hPQ h0
      constructor
      · rintro ⟨a, c, b, h, hc, hp⟩
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; exact (h0 (h.1 ▸ hc) hp).elim
        | cons y a => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨a, c, b, h.2, hc, (hPQ a).1 (h.1 ▸ hp)⟩
      · rintro ⟨a, c, b, h, hc, hq⟩
        exact ⟨x :: a, c, b, by simp [h], hc, (hPQ a).2 hq⟩
    have nb : ∀ a, x ≠ 123 → ((∀ u v, x :: a = u ++ 123 :: v → 125 ∈ v) ↔ ∀ u v, a = u ++ 123 :: v → 125 ∈ v) := by
      intro a hx; constructor
      · intro h u v e; exact h (x :: u) v (by simp [e])
      · intro h u v e
        cases u with
        | nil => simp only [List.nil_append, List.cons.injEq] at e; exact absurd e.1 hx
        | cons y u => simp only [List.cons_append, List.cons.injEq] at e; exact h u v e.2
    by_cases h1 : x = 123
    · subst h1
      simp only [pathLoop, if_true, ih]
      refine (step _ _ (fun a => ?_) (by simp)).symm
      constructor
      · rintro ⟨h, _⟩; exact ⟨fun u v e => h (123 :: u) v (by simp [e]), fun _ => h [] a rfl⟩
      · rintro ⟨h, h'⟩
        refine ⟨fun u v e => ?_, fun _ => List.mem_cons_of_mem _ (h' trivial)⟩
        cases u with
        | nil => simp only [List.nil_append, List.cons.injEq, true_and] at e; exact e ▸ h' trivial
        | cons y u => simp only [List.cons_append, List.cons.injEq] at e; exact h u v e.2
    · by_cases h2 : x = 125
      · subst h2
        simp only [pathLoop, show ¬(125 = 123) by decide, if_false, if_true, ih]
        refine (step _ _ (fun a => ?_) (by simp)).symm
        rw [nb a (by decide)]; simp
      · simp only [pathLoop, h1, h2, if_false]
        by_cases h3 : check = true ∧ pathChar x = true
        · rw [if_pos (by simp [h3.1, h3.2])]
          exact ⟨fun _ => ⟨[], x, l, rfl, (pc x).1 h3.2, fun u v e => by simp at e, fun e => by simp [h3.1] at e⟩, fun _ => rfl⟩
        · rw [if_neg (by simpa using h3), ih]
          refine (step _ _ (fun a => ?_) (fun hx hp => ?_)).symm
          · rw [nb a h1]; simp [show ¬(125 = x) from fun e => h2 e.symm]
          · have := hp.2 (by cases check <;> simp_all); simp at this
theorem checkpath_law : CheckpathLaw (ω := ω) checkpath := by
  intro E x l
  refine ⟨fun a b => by simp [checkpath, a, b], fun h => ?_⟩
  have loop : pathLoop true l = true ↔ OpenPath l := by
    rw [pathLoop_iff]; constructor
    · rintro ⟨a, c, b, h1, h2, h3, _⟩; exact ⟨a, c, b, h1, h2, h3⟩
    · rintro ⟨a, c, b, h1, h2, h3⟩; exact ⟨a, c, b, h1, h2, h3, by simp⟩
  simp only [checkpath, h, if_true]
  change (if l.length ≥ 3 ∧ l.getD 0 0 = 123 ∧ (l.getD 1 0 = 125 ∨ (l.getD 1 0 = 42 ∧ l.getD 2 0 = 125)) then true else pathLoop true l) = true ↔ _
  clear_value l
  split
  · rename_i c
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨c1, c2, c3⟩ := c
    obtain ⟨a, b, c, r, hl⟩ : ∃ a b c r, l = a :: b :: c :: r := by
      clear loop c2 c3
      match l, c1 with
      | a :: b :: c :: r, _ => exact ⟨a, b, c, r, rfl⟩
    · rw [hl] at c2 c3 ⊢
      simp only [List.getD_cons_zero, List.getD_cons_succ] at c2 c3
      rcases c3 with c3 | c3
      · exact .inl ⟨c, r, by rw [c2, c3]⟩
      · exact .inr (.inl ⟨r, by rw [c2, c3.1, c3.2]⟩)
  · rename_i c
    rw [loop]
    refine ⟨fun h => .inr (.inr h), fun h => ?_⟩
    rcases h with ⟨a, r, h⟩ | ⟨r, h⟩ | h
    · exact absurd (by simp [h]) c
    · exact absurd (by simp [h]) c
    · exact h

/-! ### Searches -/
theorem scan_run {E : IO ω} {self path : Obj} {i : Nat} {s : S ω} {r} (h : Scan E self path i s r) :
    Ends (fun n => findLoop E self path n i s) (r.1.map (·.getD E.none), r.2) ∧
    ∀ d, (∀ e, r.1 = .error e → Ends (fun n => findtextLoop E self path d n i s) (.error e, r.2)) ∧ (r.1 = .ok none → Ends (fun n => findtextLoop E self path d n i s) (.ok d, r.2)) ∧
      ∀ c, r.1 = .ok (some c) → Ends (fun n => findtextLoop E self path d n i s) ((do let t ← getText E c; if t = E.none then return E.emptyStr else return t : M ω Obj) r.2) := by
  induction h with
  | stop h =>
    refine ⟨⟨1, fun n hn => ?_⟩, fun d => ⟨fun e h => (nomatch h), fun _ => ⟨1, fun n hn => ?_⟩, fun c h => (nomatch h)⟩⟩ <;>
    · obtain ⟨k, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp [findLoop, findtextLoop, childAt_eq, h, Except.map]
  | raises h a =>
    refine ⟨⟨1, fun n hn => ?_⟩, fun d => ⟨fun e h' => ⟨1, fun n hn => ?_⟩, fun h => (nomatch h), fun c h => (nomatch h)⟩⟩ <;>
    · obtain ⟨k, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      first | (cases h'; simp [findtextLoop, childAt_eq, h, a]) | simp [findLoop, childAt_eq, h, a, Except.map]
  | found h a =>
    refine ⟨⟨1, fun n hn => ?_⟩, fun d => ⟨fun e h => (nomatch h), fun h => (nomatch h), fun c h' => ⟨1, fun n hn => ?_⟩⟩⟩ <;>
    · obtain ⟨k, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      first | (cases h'; simp [findtextLoop, childAt_eq, h, a]) | simp [findLoop, childAt_eq, h, a, Except.map]
  | next h a _ ih =>
    have up : ∀ {γ} {f g : Nat → Except Exc γ × S ω} {z}, (∀ n, f (n + 1) = g n) → Ends g z → Ends f z := fun e ⟨m, hm⟩ =>
      ⟨m + 1, fun n hn => by obtain ⟨k, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩; rw [e, hm k (by omega)]⟩
    exact ⟨up (fun n => by simp [findLoop, childAt_eq, h, a]) ih.1, fun d => ⟨fun e he => up (fun n => by simp [findtextLoop, childAt_eq, h, a]) ((ih.2 d).1 e he),
      fun he => up (fun n => by simp [findtextLoop, childAt_eq, h, a]) ((ih.2 d).2.1 he), fun c hc => up (fun n => by simp [findtextLoop, childAt_eq, h, a]) ((ih.2 d).2.2 c hc)⟩⟩
theorem scanAll_run {E : IO ω} {self path out : Obj} {i : Nat} {s : S ω} {r} (h : ScanAll E self path out i s r) :
    Ends (fun n => findallLoop E self path out n i s) (r.1.map fun _ => out, r.2) := by
  have up : ∀ {γ} {f g : Nat → Except Exc γ × S ω} {z}, (∀ n, f (n + 1) = g n) → Ends g z → Ends f z := fun e ⟨m, hm⟩ =>
    ⟨m + 1, fun n hn => by obtain ⟨k, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩; rw [e, hm k (by omega)]⟩
  induction h with
  | stop h => exact up (g := fun _ => (_, _)) (fun n => by simp only [findallLoop, childAt_eq, h, bind_run, now_run, pure_run]; rfl) ⟨0, fun _ _ => rfl⟩
  | raises h a => exact up (g := fun _ => (_, _)) (fun n => by simp only [findallLoop, childAt_eq, h, a, bind_run, now_run, pure_run]; rfl) ⟨0, fun _ _ => rfl⟩
  | full h a b => exact up (g := fun _ => (_, _)) (fun n => by simp only [findallLoop, childAt_eq, h, a, b, bind_run, now_run, pure_run, ite_run, if_true]; rfl) ⟨0, fun _ _ => rfl⟩
  | found h a b _ ih => exact up (fun n => by simp [findallLoop, childAt_eq, h, a, b]) ih
  | next h a _ ih => exact up (fun n => by simp [findallLoop, childAt_eq, h, a]) ih
theorem find_law : FindLaw (ω := ω) find := by
  intro E self path s
  refine ⟨fun n ns h => by simp [find, h], fun ns h => ⟨fun c n => ?_, fun c r hr => ?_⟩⟩
  · rcases h with rfl | rfl <;> simp [find, c]
  · rcases h with rfl | rfl <;> simpa [find, c] using (scan_run hr).1
theorem findtext_law : FindtextLaw (ω := ω) findtext := by
  intro E self path dflt s d
  refine ⟨fun n ns h => by simp [findtext, h, d], fun ns h => ⟨fun c n => ?_, fun c r hr => ?_⟩⟩
  · rcases h with rfl | rfl <;> simp [findtext, c, d]
  · have e : ∀ n, findtext E n self path dflt ns s = findtextLoop E self path d n 0 s := fun n => by rcases h with rfl | rfl <;> simp [findtext, c, d]
    simp only [e]
    have := (scan_run hr).2 d
    refine ⟨this.1, this.2.1, fun c hc z hz => ?_⟩
    have g : (do let t ← getText E c; if t = E.none then return E.emptyStr else return t : M ω Obj) r.2 = z := by
      revert hz; simp only [Then, bind_run]
      rcases getText E c r.2 with ⟨_ | t, s1⟩
      · exact Eq.symm
      · intro hz; simp only [ite_run, pure_run, hz]; split <;> simp_all
    exact g ▸ this.2.2 c hc
theorem findall_law : FindallLaw (ω := ω) findall := by
  intro E self path s
  refine ⟨fun n ns h => by simp [findall, h], fun ns h => ⟨fun c n => ?_, fun c => ⟨fun e s' he n => ?_, fun out s' ho r hr => ?_⟩⟩⟩
  · rcases h with rfl | rfl <;> simp [findall, c]
  · rcases h with rfl | rfl <;> simp [findall, c, he]
  · rcases h with rfl | rfl <;> simpa [findall, c, ho] using scanAll_run hr
theorem iterfind_law : IterfindLaw (ω := ω) iterfind := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
theorem getKey_law : GetKeyLaw (ω := ω) getKey := by
  intro E self key s
  have : ∀ (dflt : Option Obj), (dictOf s self = none → getKey E self key dflt s = (.ok (dflt.getD E.none), s)) ∧ ∀ a, dictOf s self = some a →
      Then (E.dictGet a key) s (getKey E self key dflt s) fun v s' => (v = none → getKey E self key dflt s = (.ok (dflt.getD E.none), s')) ∧ ∀ v', v = some v' → getKey E self key dflt s = (.ok v', s') := by
    intro dflt
    refine ⟨fun h => by simp [getKey, show (s.get self).extra.bind (·.attrib) = none from h], fun a h => ?_⟩
    simp only [getKey, bind_run, now_run, show (s.get self).extra.bind (·.attrib) = some a from h, Then]
    rcases E.dictGet a key s with ⟨_ | _ | v, s1⟩ <;> simp
  exact ⟨this none, fun d => this (some d)⟩
theorem createIter_law : CreateIterLaw (ω := ω) createIter := fun _ _ _ _ => rfl
theorem iter_law : IterLaw (ω := ω) iter := by
  intro E self s New
  refine ⟨rfl, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h | h, c⟩ := h
    · simp [iter, h, c, createIter, New, initStack]
    · by_cases k : E.isStr t = true <;> simp [iter, h, c, k, createIter, New, initStack]
  · rcases h with ⟨h, k⟩ | h
    · simp [iter, h, k, createIter, New, initStack]
    · by_cases k : E.isStr t = true <;> simp [iter, h, k, createIter, New, initStack]
theorem itertext_law : ItertextLaw (ω := ω) itertext := fun _ _ _ => rfl
theorem bool_law : BoolLaw (ω := ω) bool := by
  intro E self s
  simp only [bool, bind_run, now_run, pure_run, Then, count_eq]
  rcases E.warn _ _ 1 s with ⟨_ | u, s1⟩
  · rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [show kids s1 self = [] from h]
    · have := List.length_pos_iff.2 h; simp only [show ((kids s1 self).length != 0) = true from by simpa using h]
theorem keys_law : KeysLaw (ω := ω) keys := by
  intro E self s
  refine ⟨fun d h => ?_, fun h => ?_⟩ <;> simp [keys, show (s.get self).extra.bind (·.attrib) = _ from h]
theorem items_law : ItemsLaw (ω := ω) items := by
  intro E self s
  refine ⟨fun d h => ?_, fun h => ?_⟩ <;> simp [items, show (s.get self).extra.bind (·.attrib) = _ from h]
theorem length_law : LengthLaw (ω := ω) length := by
  intro self s; cases c : (s.get self).extra <;> simp [length, c, kids]
theorem makeElement_law : MakeElementLaw (ω := ω) makeElement := by
  intro E self tag d s
  simp only [makeElement, bind_run, Then]
  rcases E.copyDict d s with ⟨_ | c, s1⟩
  · rfl
  · exact fun x hx => (newElement_law E tag s1).2 c x hx
theorem repr_law : ReprLaw (ω := ω) reprOf := by
  intro E self s
  refine ⟨by simp [reprOf, toString], fun h => ?_, fun h => ⟨fun e s' he => ?_, fun r s' hr => ?_⟩⟩
  · simp [reprOf, h, toString]
  · simp only [reprOf, bind_run, now_run, ite_run, modify_run, after_run, show s.reprs.contains self = false by simpa using h, Bool.false_eq_true, if_false]
    simp only [S.get] at he ⊢; simp only [he]
  · simp only [reprOf, bind_run, now_run, ite_run, modify_run, after_run, show s.reprs.contains self = false by simpa using h, Bool.false_eq_true, if_false]
    simp only [S.get] at hr ⊢; simp only [hr]
    simp [toString, String.append_assoc]
theorem setKey_law : SetKeyLaw (ω := ω) setKey := by
  intro E self k v s z Set New
  have go : ∀ s1, (∀ d, dictOf s1 self = some d → (do let attrib ← getAttrib E self; E.dictSet attrib k v; return E.none : M ω Obj) s1 = z → Set d s1) ∧
      (∀ x, (s1.get self).extra = some x → x.attrib = none → (do let attrib ← getAttrib E self; E.dictSet attrib k v; return E.none : M ω Obj) s1 = z → New s1) := by
    intro s1
    refine ⟨fun d h e => ?_, fun x h h' e => ?_⟩
    · simp only [bind_run, getAttrib, now_run, show (s1.get self).extra.bind (·.attrib) = some d from h, pure_run] at e
      simp only [Set, Then]; rw [← e]; rcases E.dictSet d k v s1 with ⟨_ | u, s2⟩ <;> rfl
    · simp only [bind_run, getAttrib, now_run, h, h', Option.bind_some, pure_run, upd_run] at e
      simp only [New, Set, Then]; rw [← e]
      rcases E.newDict s1 with ⟨_ | d, s2⟩
      · rfl
      · intro y hy; simp only [hy, Option.map_some]
        rcases E.dictSet d k v (s2.put self _) with ⟨_ | u, s3⟩ <;> rfl
  have keep : ∀ x, (s.get self).extra = some x → (do let attrib ← getAttrib E self; E.dictSet attrib k v; return E.none : M ω Obj) s = z := fun x h => by
    simp only [z, setKey, bind_run, now_run, h, Option.isNone_some, Bool.false_eq_true, if_false, pure_run]
  refine ⟨fun d h => ?_, fun x h h' => (go s).2 x h h' (keep x h), fun h => ?_⟩
  · cases c : (s.get self).extra with
    | none => simp [dictOf, c] at h
    | some x => exact (go s).1 d h (keep x c)
  · refine (go _).2 (block none) (by rw [get_put]) rfl ?_
    simp only [z, setKey, bind_run, now_run, h, Option.isNone_none, if_true, createExtra, upd_run, staticChildren]
end PyLean.TextLibs.EtC
