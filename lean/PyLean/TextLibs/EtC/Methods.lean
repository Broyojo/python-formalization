import PyLean.TextLibs.EtC.Make

/-! Modules/_elementtree.c:743-1766, CPython 3.15.2: the methods of the C element. A loop over the children reads `self->extra` and the length again at each turn. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type} (E : IO ω)

/-- `self->extra && i < self->extra->length`, and then the child -/
def childAt (self : Obj) (i : Nat) (s : S ω) : Option Obj := (s.get self).extra.bind (·.children[i]?)
/-- `self->extra ? self->extra->length : 0` -/
def count (self : Obj) (s : S ω) : Nat := match (s.get self).extra with | some x => x.children.length | none => 0
def fuelOut : Exc := .py .modelFuel
/-- What a function does on the way out, after success and after an exception -/
def after {α : Type} (m : M ω α) (g : S ω → S ω) : M ω α := fun s => ((m s).1, g (m s).2)
@[simp] theorem after_run {α : Type} (m : M ω α) (g : S ω → S ω) (s : S ω) : after m g s = ((m s).1, g (m s).2) := rfl

/-- `_elementtree_Element_clear_impl`, :743-752 -/
def clear (self : Obj) : M ω Obj := do
  clearExtra self
  setText self ⟨E.none, false⟩
  setTail self ⟨E.none, false⟩
  return E.none
/-- `_elementtree_Element___copy___impl`, :763-797. Between the first read of `self` and the last nothing runs that could change it. -/
def copy (self : Obj) : M ω Obj := do
  let me ← now fun s => s.get self
  let element ← newElement E me.tag (me.extra.bind (·.attrib))
  setText element me.text
  setTail element me.tail
  match me.extra with
  | some x => do
    resize element x.children.length
    upd element fun e => { e with extra := e.extra.map fun y => { y with children := x.children } }
  | none => pure ()
  return element
/-- `deepcopy`, :924-973; `whole` is `_elementtree_Element___deepcopy___impl`. -/
def deepcopyOf (whole : Obj → Obj → M ω Obj) (object memo : Obj) : M ω Obj := do
  if object = E.none ∨ E.isStrExact object = true then return object
  if (← now (E.unique object)) = true then
    if E.isDictExact object = true then
      if (← now fun s => (E.dictAt object s.w).all fun kv => E.isStrExact kv.1 && E.isStrExact kv.2) = true then E.copyDict object
      else general
    else if (← now (isElemExact E object)) = true then whole object memo
    else general
  else general
where general : M ω Obj := match E.deepcopy with
  | none => err (.py (.named "RuntimeError" "deepcopy helper not found"))
  | some f => E.call f [object, memo]
/-- C goes on with memory that was never written. The model says nothing about what comes then. -/
def undefinedC : Exc := .py (.named "CUndefinedBehaviour" "a place of the array that was never written")
/-- `element->extra->length` is 0 until all children are copied. So if the array has to move out of the block for `len` children, `element_resize` (:510-518) takes nothing along of what is in it. -/
def forgets (element : Obj) (len : Nat) (s : S ω) : Bool := (s.get element).extra.any fun y => y.inline && decide (y.allocated < len)
/-- The loop of :871-895: `i` children are done, and `done` is what `element->extra->children` has then. -/
def copyChildren (dc : Obj → Obj → M ω Obj) (self element memo : Obj) : Nat → Nat → List Obj → Nat → M ω (List Obj)
  | 0, _, _, _ => err fuelOut
  | n + 1, i, done, expected => do
    match ← now (childAt self i) with
    | none => return done
    | some c => do
      let child ← dc c memo
      if (← now (isElem child)) = false then raiseTypeError E child
      else do
        let len ← now (count self)
        if (← now fun s => (s.get self).extra.isSome) = true ∧ expected ≠ len then do
          let gone ← now (forgets element len)
          resize element len
          if gone = true ∧ i ≠ 0 then err undefinedC
          else copyChildren dc self element memo n (i + 1) (done ++ [child]) len
        else copyChildren dc self element memo n (i + 1) (done ++ [child]) expected
/-- `_elementtree_Element___deepcopy___impl` from :831 to :911 -/
def deepcopyBody (dc : Obj → Obj → M ω Obj) (fuel : Nat) (self memo : Obj) : M ω Obj := do
  let tag ← dc (← now fun s => (s.get self).tag) memo
  let attrib ← match (← now fun s => (s.get self).extra).bind (·.attrib) with
    | some d => do
      let d ← dc d memo
      pure (some d)
    | none => pure none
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
    let done ← copyChildren E dc self element memo fuel 0 [] expected
    upd element fun e => { e with extra := e.extra.map fun y => { y with children := done } }
  E.dictSet memo (← E.idOf self) element
  return element
/-- `_elementtree_Element___deepcopy___impl`, :811-921 -/
def deepcopyImpl (dc : Obj → Obj → M ω Obj) (fuel : Nat) (self memo : Obj) : M ω Obj := do
  E.enter " in Element.__deepcopy__"
  after (deepcopyBody E dc fuel self memo) E.leave
/-- Both together. The list has a bound of the turns for each level of the tree; its length bounds the depth. -/
def deepcopyAll : List Nat → Obj → Obj → M ω Obj
  | [], _, _ => err fuelOut
  | n :: deeper, self, memo => deepcopyImpl E (deepcopyOf E (deepcopyAll deeper)) n self memo
/-- `sizeof(ElementObjectExtra)`: attrib, length, allocated, children and four places -/
def sizeofExtra : Nat := 8 + 8 + 8 + 8 + staticChildren * 8
/-- `_elementtree_Element___sizeof___impl`, :982-993 -/
def sizeOf (self : Obj) : M ω Nat := now fun s =>
  let e := s.get self
  E.basicSize e.ty + match e.extra with
    | some x => sizeofExtra + if x.inline = false then x.allocated * 8 else 0
    | none => 0
/-- `_elementtree_Element___getstate___impl`, :1014-1046 -/
def getState (self : Obj) : M ω Obj := do
  let children ← E.newList (← now fun s => ((s.get self).extra.map (·.children)).getD [])
  let attrib ← match (← now fun s => (s.get self).extra).bind (·.attrib) with
    | some d => pure d
    | none => E.newDict
  let e ← now fun s => s.get self
  E.buildDict [("tag", e.tag), ("_children", children), ("attrib", attrib), ("text", e.text.obj), ("tail", e.tail.obj)]
/-- `_elementtree_Element___setstate___impl`, :1175-1189; `fromPython` is `element_setstate_from_Python`. -/
def setState (fromPython : Obj → Obj → M ω Obj) (self state : Obj) : M ω Obj := do
  if E.isDictExact state = false then
    let r ← E.repr state
    err (typeError s!"Don't know how to unpickle \"{String.ofList (r.toList.take 200)}\" as an Element")
  else fromPython self state

/-- `PATHCHAR`, :1200-1201 -/
def pathChar (c : Nat) : Bool := c == 47 || c == 42 || c == 91 || c == 64 || c == 46
/-- The loop of :1215-1223 and :1231-1239 -/
def pathLoop : Bool → List Nat → Bool
  | _, [] => false
  | check, c :: l => if c = 123 then pathLoop false l else if c = 125 then pathLoop true l else if check && pathChar c then true else pathLoop check l
/-- `checkpath`, :1192-1244; the two branches differ only in the type of the letters. -/
def checkpath (tag : Obj) : Bool :=
  if E.isStr tag = true ∨ E.isBytes tag = true then
    let l := E.chars tag
    if l.length ≥ 3 ∧ l.getD 0 0 = 123 ∧ (l.getD 1 0 = 125 ∨ (l.getD 1 0 = 42 ∧ l.getD 2 0 = 125)) then true
    else pathLoop true l
  else true

/-- The loop of `find`, :1307-1321 -/
def findLoop (self path : Obj) : Nat → Nat → M ω Obj
  | 0, _ => err fuelOut
  | n + 1, i => do
    match ← now (childAt self i) with
    | none => return E.none
    | some item => do
      if (← E.eq (← now fun s => (s.get item).tag) path) = true then return item
      else findLoop self path n (i + 1)
/-- `_elementtree_Element_find_impl`, :1295-1324; an argument that is left out is `none`. -/
def find (fuel : Nat) (self path : Obj) (namespaces : Option Obj) : M ω Obj := do
  let namespaces := namespaces.getD E.none
  if checkpath E path = true ∨ namespaces ≠ E.none then E.path "find" [self, path, namespaces]
  else findLoop E self path fuel 0
/-- The loop of `findtext`, :1352-1371 -/
def findtextLoop (self path default_ : Obj) : Nat → Nat → M ω Obj
  | 0, _ => err fuelOut
  | n + 1, i => do
    match ← now (childAt self i) with
    | none => return default_
    | some item => do
      if (← E.eq (← now fun s => (s.get item).tag) path) = true then
        let text ← getText E item
        if text = E.none then return E.emptyStr else return text
      else findtextLoop self path default_ n (i + 1)
/-- `_elementtree_Element_findtext_impl`, :1338-1374 -/
def findtext (fuel : Nat) (self path : Obj) (default_ namespaces : Option Obj) : M ω Obj := do
  let default_ := default_.getD E.none
  let namespaces := namespaces.getD E.none
  if checkpath E path = true ∨ namespaces ≠ E.none then E.path "findtext" [self, path, default_, namespaces]
  else findtextLoop E self path default_ fuel 0
/-- The loop of `findall`, :1405-1417 -/
def findallLoop (self path out : Obj) : Nat → Nat → M ω Obj
  | 0, _ => err fuelOut
  | n + 1, i => do
    match ← now (childAt self i) with
    | none => return out
    | some item => do
      if (← E.eq (← now fun s => (s.get item).tag) path) = true then E.append out item
      findallLoop self path out n (i + 1)
/-- `_elementtree_Element_findall_impl`, :1387-1420 -/
def findall (fuel : Nat) (self path : Obj) (namespaces : Option Obj) : M ω Obj := do
  let namespaces := namespaces.getD E.none
  if checkpath E path = true ∨ namespaces ≠ E.none then E.path "findall" [self, path, namespaces]
  else
    let out ← E.newList []
    findallLoop E self path out fuel 0
/-- `_elementtree_Element_iterfind_impl`, :1433-1442 -/
def iterfind (self path : Obj) (namespaces : Option Obj) : M ω Obj := E.path "iterfind" [self, path, namespaces.getD E.none]
/-- `_elementtree_Element_get_impl`, :1453-1467 -/
def getKey (self key : Obj) (default_ : Option Obj) : M ω Obj := do
  match (← now fun s => (s.get self).extra).bind (·.attrib) with
  | some d => match ← E.dictGet d key with
    | some v => return v
    | none => return default_.getD E.none
  | none => return default_.getD E.none
/-- `INIT_PARENT_STACK_SIZE`, :2359 -/
def initStack : Nat := 8
/-- `create_elementiter`, :2362-2387 -/
def createIter (self tag : Obj) (gettext : Bool) : M ω Obj := fun s => (.ok s.next, s.addIter ⟨[], initStack, some self, tag, gettext⟩)
/-- `_elementtree_Element_iter_impl`, :1484-1499 -/
def iter (self : Obj) (tag : Option Obj) : M ω Obj :=
  let tag := tag.getD E.none
  let tag := if E.isStr tag = true then (if E.chars tag = [42] then E.none else tag)
    else if E.isBytes tag = true then (if E.chars tag = [42] then E.none else tag) else tag
  createIter self tag false
/-- `_elementtree_Element_itertext_impl`, :1511-1516 -/
def itertext (self : Obj) : M ω Obj := createIter self E.none true
/-- `element_bool`, :1536-1550 -/
def bool (self : Obj) : M ω Bool := do
  E.warn "DeprecationWarning" "Testing an element's truth value will always return True in future versions.  Use specific 'len(elem)' or 'elem is not None' test instead." 1
  return (← now (count self)) != 0
/-- `_elementtree_Element_items_impl`, :1600-1607 -/
def items (self : Obj) : M ω Obj := do
  match (← now fun s => (s.get self).extra).bind (·.attrib) with
  | some d => E.dictItems d
  | none => E.newList []
/-- `_elementtree_Element_keys_impl`, :1615-1622 -/
def keys (self : Obj) : M ω Obj := do
  match (← now fun s => (s.get self).extra).bind (·.attrib) with
  | some d => E.dictKeys d
  | none => E.newList []
/-- `element_length`, :1625-1632 -/
def length (self : Obj) : M ω Nat := do
  match ← now fun s => (s.get self).extra with
  | none => return 0
  | some x => return x.children.length
/-- `_elementtree_Element_makeelement_impl`, :1645-1661 -/
def makeElement (_self tag attrib : Obj) : M ω Obj := do
  let attrib ← E.copyDict attrib
  newElement E tag (some attrib)
/-- `element_repr`, :1723-1742; `cleared` says that `tag` is NULL, as it is after `tp_clear`. -/
def reprOf (self : Obj) (cleared : Bool) : M ω Obj := do
  if cleared = true then E.newStr s!"<Element at {E.address self}>"
  else if (← now fun s => s.reprs.contains self) = true then
    err (.py (.named "RuntimeError" s!"reentrant call inside {E.nameOfType (← now fun s => (s.get self).ty)}.__repr__"))
  else do
    modify fun s => { s with reprs := self :: s.reprs }
    after (do
      let r ← E.repr (← now fun s => (s.get self).tag)
      E.newStr s!"<Element {r} at {E.address self}>") fun s => { s with reprs := s.reprs.erase self }
/-- `_elementtree_Element_set_impl`, :1754-1773 -/
def setKey (self key value : Obj) : M ω Obj := do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  let attrib ← getAttrib E self
  E.dictSet attrib key value
  return E.none
end PyLean.TextLibs.EtC
