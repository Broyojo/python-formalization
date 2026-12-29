import PyLean.TextLibs.EtC.Build

/-! Modules/_elementtree.c:3147-3676, CPython 3.15.2: what the XMLParser does when expat calls it. A text of expat is the list of its bytes. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type}

/-- What the handlers call besides `BIO` -/
structure XIO (ω : Type) extends BIO ω where
  /-- `TreeBuilder_CheckExact` -/
  isBuilder : Obj → Bool
  /-- `self->names`, a dict that only `makeuniversal` sees: bytes to str -/
  names : ω → List (List Nat × Obj)
  setNames : List (List Nat × Obj) → ω → ω
  /-- `PyUnicode_DecodeUTF8(text, size, "strict")` -/
  decode : List Nat → M ω Obj
  /-- What `%s` of `PyUnicode_FromFormat` makes of bytes -/
  shown : List Nat → String
  /-- `XML_ErrorString` -/
  errorString : Nat → String
  newInt : Int → M ω Obj
  /-- `ParseError(text)` -/
  newError : String → M ω Obj
  /-- `PyObject_HasAttrWithError(parser, "doctype")` -/
  hasDoctype : M ω Bool
  /-- `XML_GetErrorLineNumber`, `XML_GetErrorColumnNumber` -/
  position : ω → Int × Int
/-- `XMLParserObject`, :3115-3141, without the parser of expat and the names -/
structure Parser where
  target : Obj
  entity : Obj
  startNs : Option Obj
  endNs : Option Obj
  start : Option Obj
  data : Option Obj
  end_ : Option Obj
  comment : Option Obj
  pi : Option Obj
  doctype : Option Obj
/-- A handler: the exception that is set when it begins, and the one that is set after it -/
def H (ω : Type) := Option Exc → S ω → Option Exc × S ω
/-- `if (PyErr_Occurred()) return;` and then the body -/
def handler (m : M ω Unit) : H ω := fun p s => match p with
  | some e => (some e, s)
  | none => match m s with
    | (.ok _, s) => (none, s)
    | (.error e, s) => (some e, s)
variable (E : XIO ω)

/-- `makeuniversal`, :3147-3210 -/
def universal (name : List Nat) : M ω Obj := do
  match (← now fun s => E.names s.w).lookup name with
  | some v => return v
  | none => do
    let v ← E.decode (if name.contains 125 = true then 123 :: name else name)
    modify fun s => { s with w := E.setNames ((name, v) :: E.names s.w) s.w }
    return v
/-- `expat_set_error`, :3217-3260: it always raises. -/
def setError (code : Nat) (line column : Int) (message : Option (List Nat)) : M ω Unit := do
  let text := match message with | some m => E.shown m | none => E.errorString code
  let error ← E.newError s!"{text}: line {line}, column {column}"
  E.setAttr error "code" (← E.newInt code)
  let l ← E.newInt line
  let c ← E.newInt column
  E.setAttr error "position" (← E.newTuple [l, c])
  err (.user error)
/-- `strncat(message, data_in, data_len < 100?data_len:100)`, :3300 -/
def undefinedEntity (data : List Nat) : List Nat := "undefined entity ".toUTF8.toList.map (·.toNat) ++ data.take 100
/-- :3276-3309 -/
def defaultBody (p : Parser) (data : List Nat) : M ω Unit := do
  let key ← E.decode ((data.drop 1).take (data.length - 2))
  match ← E.dictGet p.entity key with
  | some value =>
    if E.isBuilder p.target = true then do let _ ← handleData E.toBIO p.target value; return ()
    else match p.data with
      | some g => do let _ ← E.call g [value]; return ()
      | none => return ()
  | none => do
    let at_ ← now fun s => E.position s.w
    setError E 11 at_.1 at_.2 (some (undefinedEntity data))
/-- `expat_default_handler`, :3266-3310 -/
def defaultHandler (p : Parser) (data : List Nat) : H ω := fun e s =>
  if data.length < 2 ∨ data.head? ≠ some 38 then (e, s) else handler (defaultBody E p data) e s
/-- The attributes, :3334-3363 -/
def attrLoop (d : Obj) : List (List Nat × List Nat) → M ω Unit
  | [] => pure ()
  | (k, v) :: l => do
    let key ← universal E k
    let value ← E.decode v
    E.dictSet d key value
    attrLoop d l
def attributes (l : List (List Nat × List Nat)) : M ω (Option Obj) :=
  if l = [] then pure none else do let d ← E.newDict; attrLoop E d l; return some d
/-- `expat_start_handler`, :3313-3388 -/
def startHandler (p : Parser) (tag : List Nat) (attrs : List (List Nat × List Nat)) : H ω := handler do
  let tag ← universal E tag
  let attrib ← attributes E attrs
  if E.isBuilder p.target = true then do let _ ← handleStart E.toBIO p.target tag attrib; return ()
  else match p.start with
    | some g => do
      let d ← match attrib with | some d => pure d | none => E.newDict
      let _ ← E.call g [tag, d]; return ()
    | none => return ()
/-- `expat_data_handler`, :3391-3417 -/
def dataHandler (p : Parser) (data : List Nat) : H ω := handler do
  let data ← E.decode data
  if E.isBuilder p.target = true then do let _ ← handleData E.toBIO p.target data; return ()
  else match p.data with
    | some g => do let _ ← E.call g [data]; return ()
    | none => return ()
/-- `expat_end_handler`, :3420-3445 -/
def endHandler (p : Parser) (tag : List Nat) : H ω := handler do
  if E.isBuilder p.target = true then do let _ ← handleEnd E.toBIO p.target E.none; return ()
  else match p.end_ with
    | some g => do let tag ← universal E tag; let _ ← E.call g [tag]; return ()
    | none => return ()
/-- `expat_start_ns_handler`, :3448-3500; `none` is NULL. -/
def startNsHandler (p : Parser) (pfx uri : Option (List Nat)) : H ω := handler do
  if E.isBuilder p.target = true then do
    let b ← now fun s => s.bld p.target
    if b.eventsAppend.isSome = true ∧ b.startNsEvent.isSome = true then do
      let x ← E.decode (pfx.getD [])
      let y ← E.decode (uri.getD [])
      let _ ← handleStartNs E.toBIO p.target x y
  else match p.startNs with
    | some g => do let x ← E.decode (pfx.getD []); let y ← E.decode (uri.getD []); let _ ← E.call g [x, y]; return ()
    | none => return ()
/-- `expat_end_ns_handler`, :3503-3533 -/
def endNsHandler (p : Parser) (pfx : Option (List Nat)) : H ω := handler do
  if E.isBuilder p.target = true then do
    let b ← now fun s => s.bld p.target
    if b.eventsAppend.isSome = true ∧ b.endNsEvent.isSome = true then do let _ ← handleEndNs E.toBIO p.target E.none
  else match p.endNs with
    | some g => do let x ← E.decode (pfx.getD []); let _ ← E.call g [x]; return ()
    | none => return ()
/-- `expat_comment_handler`, :3536-3566 -/
def commentHandler (p : Parser) (text : List Nat) : H ω := handler do
  if E.isBuilder p.target = true then do let x ← E.decode text; let _ ← handleComment E.toBIO p.target x; return ()
  else match p.comment with
    | some g => do let x ← E.decode text; let _ ← E.call g [x]; return ()
    | none => return ()
def orNone : Option (List Nat) → M ω Obj
  | some t => universal E t
  | none => pure E.none
/-- `expat_start_doctype_handler`, :3569-3625 -/
def doctypeHandler (p : Parser) (name : List Nat) (sysid pubid : Option (List Nat)) : H ω := handler do
  let n ← universal E name
  let s ← orNone E sysid
  let q ← orNone E pubid
  match p.doctype with
  | some g => do let _ ← E.call g [n, q, s]; return ()
  | none => do
    if (← E.hasDoctype) = true then
      E.warn "RuntimeWarning" "The doctype() method of XMLParser is ignored.  Define doctype() method on the TreeBuilder target." 1
/-- `expat_pi_handler`, :3628-3676 -/
def piHandler (p : Parser) (target data : List Nat) : H ω := handler do
  if E.isBuilder p.target = true then do
    let b ← now fun s => s.bld p.target
    if (b.eventsAppend.isSome = true ∧ b.piEvent.isSome = true) ∨ b.insertPis = true then do
      let x ← E.decode target
      let y ← E.decode data
      let _ ← handlePi E.toBIO p.target x y
  else match p.pi with
    | some g => do let x ← E.decode target; let y ← E.decode data; let _ ← E.call g [x, y]; return ()
    | none => return ()
end PyLean.TextLibs.EtC
