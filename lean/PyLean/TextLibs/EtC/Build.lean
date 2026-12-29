import PyLean.TextLibs.EtC.Methods

/-! Modules/_elementtree.c:2433-3106, CPython 3.15.2: the TreeBuilder. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}

/-- What the builder calls besides `IO` -/
structure BIO (ω : Type) extends IO ω where
  /-- `PyObject_GetAttr`, `PyObject_SetAttr` -/
  getAttr : Obj → String → M ω Obj
  setAttr : Obj → String → Obj → M ω Unit
  /-- `PyNumber_Add` -/
  plus : Obj → Obj → M ω Obj
  /-- `PyList_SetSlice(list, end, end, items)` -/
  extend : Obj → Obj → M ω Unit
  /-- `PyObject_CallMethodOneArg` -/
  method : Obj → String → Obj → M ω Obj
  isBytesExact : Obj → Bool
  /-- `_PyBytes_Resize(&data, size + 1)` and the new last byte: the bytes object after it -/
  grow : Obj → Nat → M ω Obj
  isCallable : Obj → Bool
  /-- `st->comment_factory` and `st->pi_factory` of the module, or NULL -/
  factories : ω → Option Obj × Option Obj
  setCommentFactory : Option Obj → ω → ω
  setPiFactory : Option Obj → ω → ω
variable (E : BIO ω)

/-- C reads a pointer that is NULL. The model says nothing about what comes then. -/
def undefinedNull : Exc := .py (.named "CUndefinedBehaviour" "a pointer that is NULL")
/-- `PyErr_SetString(st->parseerror_obj, "multiple elements on top level")` -/
def parseError : Exc := .py (.named "ParseError" "multiple elements on top level")

/-- `treebuilder_new`, :2433-2461; `PyList_New(20)` has 20 places that hold NULL. -/
def builderNew : M ω Obj := fun s => (.ok s.next, s.addB ⟨none, E.none, E.none, none, none, List.replicate 20 none, 0, none, none, none, none, none, none, none, none, none, none, false, false⟩)
/-- `_elementtree_TreeBuilder___init___impl`, :2476-2514 -/
def builderInit (self element comment pi : Obj) (insertComments insertPis : Bool) : M ω Unit := do
  if element ≠ E.none then updB self fun b => { b with elementFactory := some element } else updB self fun b => { b with elementFactory := none }
  let c ← if comment = E.none then now fun s => (E.factories s.w).1 else pure (some comment)
  match c with
  | some c => updB self fun b => { b with commentFactory := some c, insertComments := insertComments }
  | none => updB self fun b => { b with commentFactory := none, insertComments := false }
  let p ← if pi = E.none then now fun s => (E.factories s.w).2 else pure (some pi)
  match p with
  | some p => updB self fun b => { b with piFactory := some p, insertPis := insertPis }
  | none => updB self fun b => { b with piFactory := none, insertPis := false }
/-- `_elementtree__set_factories_impl`, :2590-2624 -/
def setFactories (comment pi : Obj) : M ω Obj := do
  if E.isCallable comment = false ∧ comment ≠ E.none then err (typeError ("Comment factory must be callable, not " ++ cut 100 (E.tpName comment)))
  else if E.isCallable pi = false ∧ pi ≠ E.none then err (typeError ("PI factory must be callable, not " ++ cut 100 (E.tpName pi)))
  else
  let old ← now fun s => E.factories s.w
  let t ← E.newTuple [old.1.getD E.none, old.2.getD E.none]
  modify fun s => { s with w := E.setCommentFactory (if comment = E.none then none else some comment) s.w }
  modify fun s => { s with w := E.setPiFactory (if pi = E.none then none else some pi) s.w }
  return t
/-- `treebuilder_extend_element_text_or_tail`, :2627-2679; `*data` is `self->data`, `*dest` is the text or the tail of the element. -/
def extendText (self element : Obj) (tail : Bool) : M ω Unit := do
  match ← now fun s => (s.bld self).data with
  | none => err undefinedNull
  | some d => do
    let p ← now fun s => if tail = true then (s.get element).tail else (s.get element).text
    let exact ← now (isElemExact E.toIO element)
    if exact = true ∧ p.obj = E.none then do
      if tail = true then setTail element ⟨d, E.isListExact d⟩ else setText element ⟨d, E.isListExact d⟩
      updB self fun b => { b with data := none }
    else if exact = true ∧ p.joined = true then do
      E.extend p.obj d
      updB self fun b => { b with data := none }
    else do
      let name := if tail = true then "tail" else "text"
      let prev ← E.getAttr element name
      match ← now fun s => (s.bld self).data with
      | none => err undefinedNull
      | some d => do
        let joined ← listJoin E.toIO d
        let joined ← if prev ≠ E.none then E.plus prev joined else pure joined
        E.setAttr element name joined
        updB self fun b => { b with data := none }
/-- `treebuilder_flush_data`, :2682-2700 -/
def flushData (self : Obj) : M ω Unit := do
  let b ← now fun s => s.bld self
  if b.data.isNone = true then return ()
  match b.lastForTail with
  | none => extendText E self b.last false
  | some e => extendText E self e true
/-- `treebuilder_add_subelement`, :2703-2718 -/
def addChild (element child : Obj) : M ω Unit := do
  if (← now (isElemExact E.toIO element)) = true then addSubelement E.toIO element child
  else do let _ ← E.method element "append" child; return ()
/-- `treebuilder_append_event`, :2721-2736 -/
def appendEvent (self : Obj) (action : Option Obj) (node : Obj) : M ω Unit := match action with
  | none => pure ()
  | some a => do
    let event ← E.newTuple [a, node]
    match ← now fun s => (s.bld self).eventsAppend with
    | none => err undefinedNull
    | some g => do let _ ← E.call g [event]; return ()
/-- The node of :2755-2775 -/
def makeNode (self tag : Obj) (attrib : Option Obj) : M ω Obj := do
  match ← now fun s => (s.bld self).elementFactory with
  | none => newElement E.toIO tag attrib
  | some g => match attrib with
    | none => do let d ← E.newDict; E.call g [tag, d]
    | some d => E.call g [tag, d]
/-- `treebuilder_handle_start`, :2742-2811 -/
def handleStart (self tag : Obj) (attrib : Option Obj) : M ω Obj := do
  flushData E self
  let node ← makeNode E self tag attrib
  let this ← now fun s => (s.bld self).this
  updB self fun b => { b with lastForTail := none }
  if this ≠ E.none then addChild E this node
  else if (← now fun s => (s.bld self).root).isSome = true then err parseError
  else updB self fun b => { b with root := some node }
  updB self fun b => { b with stack := if b.index < b.stack.length then b.stack.set b.index (some this) else b.stack ++ [some this], index := b.index + 1, this := node, last := node }
  appendEvent E self (← now fun s => (s.bld self).startEvent) node
  return node
/-- `treebuilder_handle_data`, :2814-2849 -/
def handleData (self data : Obj) : M ω Obj := do
  let b ← now fun s => s.bld self
  match b.data with
  | none => if b.last = E.none then return E.none else do
    updB self fun b => { b with data := some data }
    return E.none
  | some d => do
    if E.isBytesExact d = true ∧ (← now (E.unique d)) = true ∧ E.isBytesExact data = true ∧ (E.chars data).length = 1 then do
      let d ← E.grow d ((E.chars data).headD 0)
      updB self fun b => { b with data := some d }
    else if E.isListExact d = true then E.append d data
    else do
      let l ← E.newList [d, data]
      updB self fun b => { b with data := some l }
    return E.none
/-- `treebuilder_handle_end`, :2852-2882; the tag is not looked at. -/
def handleEnd (self _tag : Obj) : M ω Obj := do
  flushData E self
  let b ← now fun s => s.bld self
  if b.index = 0 then err (.py (.indexError "pop from empty stack"))
  else match (b.stack[b.index - 1]?).join with
  | none => err undefinedNull
  | some p => do
    updB self fun b => { b with last := b.this, lastForTail := some b.this, index := b.index - 1, this := p }
    appendEvent E self b.endEvent b.this
    return b.this
/-- What :2896-2905 and :2937-2946 do with a new comment or pi -/
def insertNode (self node : Obj) (insert : Bool) : M ω Unit := do
  let this ← now fun s => (s.bld self).this
  if insert = true ∧ this ≠ E.none then do
    addChild E this node
    updB self fun b => { b with lastForTail := some node }
/-- :2911-2914 and the like: an event of a kind that may be off -/
def report (self : Obj) (kind : Builder → Option Obj) (node : Obj) : M ω Unit := do
  let b ← now fun s => s.bld self
  if b.eventsAppend.isSome = true ∧ (kind b).isSome = true then appendEvent E self (kind b) node
/-- `treebuilder_handle_comment`, :2885-2920 -/
def handleComment (self text : Obj) : M ω Obj := do
  flushData E self
  let comment ← match ← now fun s => (s.bld self).commentFactory with
    | some g => do
      let c ← E.call g [text]
      insertNode E self c (← now fun s => (s.bld self).insertComments)
      pure c
    | none => pure text
  report E self (·.commentEvent) comment
  return comment
/-- `treebuilder_handle_pi`, :2923-2963 -/
def handlePi (self target text : Obj) : M ω Obj := do
  flushData E self
  let pi ← match ← now fun s => (s.bld self).piFactory with
    | some g => do
      let c ← E.call g [target, text]
      insertNode E self c (← now fun s => (s.bld self).insertPis)
      pure c
    | none => E.newTuple [target, text]
  report E self (·.piEvent) pi
  return pi
/-- `treebuilder_handle_start_ns`, :2966-2984 -/
def handleStartNs (self pfx uri : Obj) : M ω Obj := do
  let b ← now fun s => s.bld self
  if b.eventsAppend.isSome = true ∧ b.startNsEvent.isSome = true then do
    let parcel ← E.newTuple [pfx, uri]
    appendEvent E self b.startNsEvent parcel
  return E.none
/-- `treebuilder_handle_end_ns`, :2987-2996 -/
def handleEndNs (self pfx : Obj) : M ω Obj := do
  report E self (·.endNsEvent) pfx
  return E.none
/-- `treebuilder_done`, :3065-3077 -/
def builderDone (self : Obj) : M ω Obj := now fun s => ((s.bld self).root).getD E.none
/-- The methods, :3010-3106 -/
def dataMethod (self data : Obj) : M ω Obj := handleData E self data
def endMethod (self tag : Obj) : M ω Obj := handleEnd E self tag
def commentMethod (self text : Obj) : M ω Obj := handleComment E self text
def piMethod (self target : Obj) (text : Option Obj) : M ω Obj := handlePi E self target (text.getD E.none)
def closeMethod (self : Obj) : M ω Obj := builderDone E self
def startMethod (self tag attrs : Obj) : M ω Obj := handleStart E self tag (some attrs)
end PyLean.TextLibs.EtC
