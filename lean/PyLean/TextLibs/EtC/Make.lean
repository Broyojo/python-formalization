import PyLean.TextLibs.EtC.Base

/-! Modules/_elementtree.c:196-659, 2056-2143, CPython 3.15.2: how elements are made, the extra block, and the attributes tag, text, tail and attrib. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type} (E : IO ω)

/-- `STATIC_CHILDREN`, :34 -/
def staticChildren : Nat := 4
def maxS : Nat := 2 ^ 63 - 1
/-- `list_join`, :196-208 -/
def listJoin (list : Obj) : M ω Obj := E.join E.emptyStr list
/-- `is_empty_dict`, :213-216 -/
def isEmptyDict (x : Obj) : M ω Bool := now fun s => E.isDictExact x && (E.dictAt x s.w).length == 0
/-- `create_extra`, :272-287: the old block, if there is one, is not looked at. -/
def createExtra (self : Obj) (attrib : Option Obj) : M ω Unit := upd self fun e => { e with extra := some ⟨attrib, [], staticChildren, true⟩ }
/-- `clear_extra`, :310-323 -/
def clearExtra (self : Obj) : M ω Unit := do
  if (← now fun s => (s.get self).extra).isNone then return ()
  upd self fun e => { e with extra := none }
/-- `create_new_element`, :329-352 -/
def newElement (tag : Obj) (attrib : Option Obj) : M ω Obj := do
  let self ← alloc ⟨E.elementType, tag, ⟨E.none, false⟩, ⟨E.none, false⟩, none⟩
  match attrib with
  | some d => if (← isEmptyDict E d) = false then createExtra self (some d)
  | none => pure ()
  return self
/-- `element_new`, :355-366: the arguments are not looked at. -/
def elementNew (type : Obj) (_args : List Obj) (_kwds : Option Obj) : M ω Obj := alloc ⟨type, E.none, ⟨E.none, false⟩, ⟨E.none, false⟩, none⟩
/-- `get_attrib_from_keywords`, :377-406 -/
def attribFromKeywords (kwds : Obj) : M ω Obj := do
  let attrib ← match ← E.popAttrib kwds with
    | some a => if E.isAnyDict a = false then err (typeError s!"attrib must be dict or frozendict, not {E.fullName a}") else E.copyAsDict a
    | none => E.newDict
  E.update attrib kwds
  return attrib
/-- `_set_joined_ptr`, :64-70 -/
def setText (self : Obj) (p : Slot) : M ω Unit := upd self fun e => { e with text := p }
def setTail (self : Obj) (p : Slot) : M ω Unit := upd self fun e => { e with tail := p }
/-- `PyArg_ParseTuple` for a number of arguments that does not fit -/
def takes (name : String) (lo hi n : Nat) : Exc :=
  let k := if n < lo then lo else hi
  typeError s!"{name}() takes {if n < lo then "at least" else "at most"} {k} argument{if k = 1 then "" else "s"} ({n} given)"
/-- `element_init` from :433 on -/
def initWith (self tag : Obj) (attrib kwds : Option Obj) : M ω Unit := do
  match attrib with
  | some a => if E.isAnyDict a = false then err (typeError s!"Element() argument 2 must be dict or frozendict, not {E.fullName a}")
  | none => pure ()
  let attrib ← match attrib, kwds with
    | some a, k => do
      let d ← E.copyAsDict a
      match k with
      | some k => E.update d k
      | none => pure ()
      pure (some d)
    | none, some k => do pure (some (← attribFromKeywords E k))
    | none, none => pure none
  match attrib with
  | some d => if (← isEmptyDict E d) = false then createExtra self (some d)
  | none => pure ()
  upd self fun e => { e with tag := tag }
  setText self ⟨E.none, false⟩
  setTail self ⟨E.none, false⟩
/-- `element_init`, :417-469 -/
def elementInit (self : Obj) (args : List Obj) (kwds : Option Obj) : M ω Unit := match args with
  | [tag] => initWith E self tag none kwds
  | [tag, a] => initWith E self tag (some a) kwds
  | l => err (takes "Element" 1 2 l.length)
/-- `element_resize`, :472-527 -/
def resize (self : Obj) (extra : Nat) : M ω Unit := do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  let x ← now fun s => (s.get self).extra.getD ⟨none, [], 0, true⟩
  let size := x.children.length + extra
  if size > x.allocated then
    let size := size / 8 + (if size < 9 then 3 else 6) + size
    let size := if size = 0 then 1 else size
    if size > maxS / 8 then err (.py (.named "MemoryError" ""))
    else upd self fun e => { e with extra := some { x with allocated := size, inline := false } }
/-- `raise_type_error`, :530-535 -/
def raiseTypeError {α : Type} (x : Obj) : M ω α := err (typeError s!"expected an Element, not \"{cut 200 (E.tpName x)}\"")
/-- `element_add_subelement`, :538-555 -/
def addSubelement (self x : Obj) : M ω Unit := do
  if (← now (isElem x)) = false then raiseTypeError E x
  else
  resize self 1
  upd self fun e => { e with extra := e.extra.map fun y => { y with children := y.children ++ [x] } }
/-- `element_get_attrib`, :558-571 -/
def getAttrib (self : Obj) : M ω Obj := do
  match (← now fun s => (s.get self).extra).bind (·.attrib) with
  | some d => return d
  | none => do
    let d ← E.newDict
    upd self fun e => { e with extra := e.extra.map fun y => { y with attrib := some d } }
    return d
/-- `element_get_text`, :574-592 -/
def getText (self : Obj) : M ω Obj := do
  let p ← now fun s => (s.get self).text
  if p.joined = true ∧ E.isListExact p.obj = true then
    let t ← listJoin E p.obj
    upd self fun e => { e with text := ⟨t, false⟩ }
    return t
  return p.obj
/-- `element_get_tail`, :595-613 -/
def getTail (self : Obj) : M ω Obj := do
  let p ← now fun s => (s.get self).tail
  if p.joined = true ∧ E.isListExact p.obj = true then
    let t ← listJoin E p.obj
    upd self fun e => { e with tail := ⟨t, false⟩ }
    return t
  return p.obj
/-- `converterr`, Python/getargs.c:673-687, in a message of `seterror` -/
def mustBe (fn : String) (i : Nat) (type : String) (x : Obj) : Exc := typeError s!"{fn}() argument {i} must be {type}, not {if x = E.none then "None" else cut 50 (E.tpName x)}"
/-- `subelement` from :632 on -/
def subWith (parent tag : Obj) (attrib kwds : Option Obj) : M ω Obj := do
  if (← now (isElem parent)) = false then err (mustBe E "SubElement" 1 "xml.etree.ElementTree.Element" parent)
  else
  match attrib with
  | some a => if E.isDict a = false then err (mustBe E "SubElement" 3 "dict" a)
  | none => pure ()
  let attrib ← match attrib, kwds with
    | some a, k => do
      let d ← E.copyDict a
      match k with
      | some k => E.update d k
      | none => pure ()
      pure (some d)
    | none, some k => do pure (some (← attribFromKeywords E k))
    | none, none => pure none
  let elem ← newElement E tag attrib
  addSubelement E parent elem
  return elem
/-- `subelement`, :616-659 -/
def subelement (args : List Obj) (kwds : Option Obj) : M ω Obj := match args with
  | [p, t] => subWith E p t none kwds
  | [p, t, a] => subWith E p t (some a) kwds
  | l => err (takes "SubElement" 2 3 l.length)
/-- `element_tag_getter`, :2056-2061 -/
def tagGetter (self : Obj) : M ω Obj := now fun s => (s.get self).tag
/-- `element_text_getter`, :2064-2068; `element_tail_getter`, :2071-2075 -/
def textGetter (self : Obj) : M ω Obj := getText E self
def tailGetter (self : Obj) : M ω Obj := getTail E self
/-- `element_attrib_getter`, :2078-2088 -/
def attribGetter (self : Obj) : M ω Obj := do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  getAttrib E self
/-- `_VALIDATE_ATTR_VALUE`, :2091-2097 -/
def cantDelete : Exc := .py (.named "AttributeError" "can't delete element attribute")
/-- `element_tag_setter`, :2100-2106; no value is a deletion. -/
def tagSetter (self : Obj) : Option Obj → M ω Unit
  | none => err cantDelete
  | some v => upd self fun e => { e with tag := v }
/-- `element_text_setter`, :2109-2115 -/
def textSetter (self : Obj) : Option Obj → M ω Unit
  | none => err cantDelete
  | some v => setText self ⟨v, false⟩
/-- `element_tail_setter`, :2118-2124 -/
def tailSetter (self : Obj) : Option Obj → M ω Unit
  | none => err cantDelete
  | some v => setTail self ⟨v, false⟩
/-- `element_attrib_setter`, :2127-2143 -/
def attribSetter (self : Obj) : Option Obj → M ω Unit
  | none => err cantDelete
  | some v =>
    if E.isAnyDict v = false then err (typeError s!"attrib must be dict or frozendict, not {E.fullName v}")
    else do
      if (← now fun s => (s.get self).extra).isNone then createExtra self none
      upd self fun e => { e with extra := e.extra.map fun y => { y with attrib := some v } }
end PyLean.TextLibs.EtC
