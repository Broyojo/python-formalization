import PyLean.TextLibs.EtC.Expat

/-! Modules/_elementtree.c:3115-3143, :3681-4291, CPython 3.15.2: the object XMLParser and its methods. The parser of expat is outside: `XML_Parse` runs the handlers of `Expat.lean` when it finds something. -/

namespace PyLean.TextLibs.EtC
open PyLean

/-- What the C code tells expat; there is no answer that it looks at. -/
inductive Tell
  | salt | userData | namespaceHandler | elementHandler | defaultHandler | dataHandler | commentHandler | piHandler | doctypeHandler | unknownEncoding
  /-- `XML_SetEncoding(parser, "utf-8")`, `XML_SetReparseDeferralEnabled(parser, on)` -/
  | utf8 | deferral (on : Bool)
  deriving DecidableEq, Repr
/-- `XMLParserObject`, :3115-3141; `none` is NULL. -/
structure XP where
  parser : Option Nat
  target : Option Obj
  entity : Option Obj
  names : Option (List (List Nat × Obj))
  startNs : Option Obj
  endNs : Option Obj
  start : Option Obj
  data : Option Obj
  end_ : Option Obj
  comment : Option Obj
  pi : Option Obj
  close : Option Obj
  doctype : Option Obj
  deriving DecidableEq, Repr
def noXP : XP := ⟨none, none, none, none, none, none, none, none, none, none, none, none, none⟩
/-- The world with the parsers -/
structure PW (ω : Type) where
  ps : Obj → Option XP
  w : ω
variable {ω : Type}
abbrev SP (ω : Type) := S (PW ω)
def getXP (s : SP ω) (a : Obj) : XP := (s.w.ps a).getD noXP
def putXP (s : SP ω) (a : Obj) (p : XP) : SP ω := { s with w := { s.w with ps := fun x => if x = a then some p else s.w.ps x } }
def setP (a : Obj) (f : XP → XP) : M (PW ω) Unit := modify fun s => putXP s a (f (getXP s a))
/-- `self->parser`; no method uses it before `__init__`. -/
def exp (s : SP ω) (a : Obj) : Nat := (getXP s a).parser.getD 0

/-- What the methods call besides `XIO` -/
structure PIO (ω : Type) extends XIO (PW ω) where
  /-- `XML_ParserCreate_MM(encoding, handlers, "}")`: a new parser of expat -/
  create : Option (List Nat) → M (PW ω) Nat
  tell : Nat → Tell → SP ω → SP ω
  /-- `XML_Parse(parser, data, size, final)`: whether expat had no error; an exception that is set after it is the outcome. -/
  parse : Nat → List Nat → Bool → M (PW ω) Bool
  /-- `XML_GetErrorCode`, `XML_GetErrorLineNumber`, `XML_GetErrorColumnNumber` -/
  errorCode : Nat → SP ω → Nat
  place : Nat → SP ω → Int × Int
  /-- `PyErr_ExceptionMatches(PyExc_AttributeError)` -/
  isAttributeError : Exc → SP ω → Bool
  /-- `PyUnicode_AsUTF8AndSize`, `PyUnicode_AsEncodedString(x, "utf-8", "surrogatepass")` -/
  utf8 : Obj → M (PW ω) (List Nat)
  encodePass : Obj → M (PW ω) (List Nat)
  /-- `PyObject_GetBuffer(x, &view, PyBUF_SIMPLE)`: `view.len` -/
  buffer : Obj → M (PW ω) Nat
  /-- The bytes at `view.buf` as they are at this moment, while the view is held: code that runs meanwhile can write over them, and cannot change their number. -/
  memory : Obj → SP ω → List Nat
  /-- `PyBuffer_Release(&view)`, which can run `__release_buffer__`; an exception of it is not passed on. -/
  release : Obj → SP ω → SP ω
  /-- `EXPAT(st, SetReparseDeferralEnabled) != NULL` -/
  hasDeferral : Bool
  /-- `XML_MAJOR_VERSION`, `XML_MINOR_VERSION`, `XML_MICRO_VERSION` -/
  version : Nat × Nat × Nat
variable (E : PIO ω)
def tell (self : Obj) (t : Tell) : M (PW ω) Unit := modify fun s => E.tell (exp s self) t s
/-- Runs a call and gives its outcome: a NULL can be stored before it is looked at. -/
def trying {ω α : Type} (m : M ω α) : M ω (Except Exc α) := fun s => (.ok (m s).1, (m s).2)
def give {ω α : Type} : Except Exc α → M ω α
  | .ok a => pure a
  | .error e => err e

/-- `xmlparser_new`, :3681-3698. The arguments are not looked at. -/
def parserNew (_args _kwds : Option Obj) : M (PW ω) Obj := fun s =>
  (.ok s.next, { s with next := s.next + 1, w := { s.w with ps := fun x => if x = s.next then some noXP else s.w.ps x } })
/-- `ignore_attribute_error`, :3701-3710; `value` is NULL with an exception, or an object. -/
def ignoreAttributeError (value : Except Exc Obj) : M (PW ω) Unit := do
  match value with
  | .error e => if (← now fun s => E.isAttributeError e s) = false then err e
  | .ok _ => return ()
/-- One handler of the target: `self->handle_x = PyObject_GetAttrString(target, name); if (ignore_attribute_error(...)) return -1;` -/
def getHandlers (self target : Obj) : List (String × (XP → Option Obj → XP)) → M (PW ω) Unit
  | [] => return ()
  | (name, put) :: l => do
    let v ← trying (E.getAttr target name)
    setP self fun p => put p v.toOption
    ignoreAttributeError E v
    getHandlers self target l
/-- :3800-3840 -/
def configure (self : Obj) : M (PW ω) Unit := do
  let p ← now fun s => getXP s self
  tell E self .userData
  if p.startNs.isSome = true ∨ p.endNs.isSome = true then tell E self .namespaceHandler
  tell E self .elementHandler
  tell E self .defaultHandler
  tell E self .dataHandler
  if p.comment.isSome = true then tell E self .commentHandler
  if p.pi.isSome = true then tell E self .piHandler
  tell E self .doctypeHandler
  tell E self .unknownEncoding
/-- The methods of a target, in the order of :3762-3797 -/
def methods : List (String × (XP → Option Obj → XP)) :=
  [("start_ns", fun p v => { p with startNs := v }), ("end_ns", fun p v => { p with endNs := v }), ("start", fun p v => { p with start := v }), ("data", fun p v => { p with data := v }),
    ("end", fun p v => { p with end_ := v }), ("comment", fun p v => { p with comment := v }), ("pi", fun p v => { p with pi := v }), ("close", fun p v => { p with close := v }), ("doctype", fun p v => { p with doctype := v })]
/-- :3760-3843 -/
def initTarget (self target : Obj) : M (PW ω) Unit := do
  setP self fun p => { p with target := some target }
  getHandlers E self target methods
  configure E self
/-- `_elementtree_XMLParser___init___impl`, :3722-3843 -/
def parserInit (self target : Obj) (encoding : Option (List Nat)) : M (PW ω) Unit := do
  let d ← E.newDict
  setP self fun p => { p with entity := some d }
  setP self fun p => { p with names := some [] }
  let x ← E.create encoding
  setP self fun p => { p with parser := some x }
  tell E self .salt
  if target ≠ E.none then initTarget E self target
  else do initTarget E self (← builderNew E.toBIO)
/-- `_check_xmlparser`, :3906-3915 -/
def checkParser (self : Obj) : M (PW ω) Unit := do
  if (← now fun s => getXP s self).target = none then err (.py (.valueError "XMLParser.__init__() wasn't called"))
/-- `expat_parse`, :3918-3941 -/
def expatParse (self : Obj) (data : List Nat) (final : Bool) : M (PW ω) Obj := do
  let ok ← E.parse (← now fun s => exp s self) data final
  if ok = false then do
    let code ← now fun s => E.errorCode (exp s self) s
    let at_ ← now fun s => E.place (exp s self) s
    setError E.toXIO code at_.1 at_.2 none
  return E.none
/-- `n` bytes of the memory at `data + at_`, read now -/
def part (data : SP ω → List Nat) (at_ n : Nat) : M (PW ω) (List Nat) := now fun s => ((data s).drop at_).take n
/-- `expat_parse_large`, :3947-3962, with the size of a piece. `data` is a pointer: what is there is read when a piece goes to expat. `at_` is how far it was moved, `left` is `data_len`. -/
def parsePieces (size : Nat) (self : Obj) (data : SP ω → List Nat) (final : Bool) : Nat → Nat → Nat → M (PW ω) Obj
  | 0, at_, left => do expatParse E self (← part data at_ left) final
  | n + 1, at_, left => if size < left then do let _ ← expatParse E self (← part data at_ size) false; parsePieces size self data final n (at_ + size) (left - size)
    else do expatParse E self (← part data at_ left) final
/-- `MAX_CHUNK_SIZE` is `1 << 20`, :3944. -/
def parseLarge (self : Obj) (data : SP ω → List Nat) (len : Nat) (final : Bool) : M (PW ω) Obj := parsePieces E (2 ^ 20) self data final len 0 len
/-- Bytes that nothing can change: of a str or of a bytes object -/
def parseFixed (self : Obj) (data : List Nat) (final : Bool) : M (PW ω) Obj := parseLarge E self (fun _ => data) data.length final
/-- `_elementtree_XMLParser_close_impl`, :3970-3996 -/
def parserClose (self : Obj) : M (PW ω) Obj := do
  checkParser self
  let res ← expatParse E self [] true
  let p ← now fun s => getXP s self
  if E.isBuilder (p.target.getD 0) = true then builderDone E.toBIO (p.target.getD 0)
  else match p.close with
    | some g => E.call g []
    | none => return res
/-- `_elementtree_XMLParser_flush_impl`, :4004-4030 -/
def parserFlush (self : Obj) : M (PW ω) Obj := do
  checkParser self
  if E.hasDeferral = false then return E.none
  else do
    tell E self (.deferral false)
    let res ← trying (expatParse E self [] false)
    tell E self (.deferral true)
    give res
/-- `_elementtree_XMLParser_feed_impl`, :4041-4069 -/
def parserFeed (self data : Obj) : M (PW ω) Obj := do
  checkParser self
  if E.isStr data = true then do
    let b ← E.utf8 data
    tell E self .utf8
    parseFixed E self b false
  else do
    let len ← E.buffer data
    let res ← trying (parseLarge E self (E.memory data) len false)
    modify (E.release data)
    give res
/-- One turn of the loop of `_parse_whole`, :4104-4149: `false` ends it. -/
def readOnce (self reader : Obj) (first : Bool) : M (PW ω) Bool := do
  let buffer ← E.call reader [← E.newInt (64 * 1024)]
  if E.isStrExact buffer = true then
    if E.chars buffer = [] then return false
    else do
      if first = true then tell E self .utf8
      let b ← E.encodePass buffer
      let _ ← parseFixed E self b false
      return true
  else if E.isBytesExact buffer = false ∨ E.chars buffer = [] then return false
  else do let _ ← parseFixed E self (E.chars buffer) false; return true
/-- `none`: the fuel is at its end. -/
def readLoop (self reader : Obj) : Nat → Bool → SP ω → Option (Except Exc Unit × SP ω)
  | 0, _, _ => none
  | n + 1, first, s => match readOnce E self reader first s with
    | (.ok true, s) => readLoop self reader n false s
    | (.ok false, s) => some (.ok (), s)
    | (.error e, s) => some (.error e, s)
/-- The end of `_parse_whole`, :4151-4160 -/
def wholeEnd (self : Obj) : M (PW ω) Obj := do
  let res ← expatParse E self [] true
  let t ← now fun s => (getXP s self).target.getD 0
  if E.isBuilder t = true then builderDone E.toBIO t else return res
/-- `_elementtree_XMLParser__parse_whole_impl`, :4080-4160 -/
def parseWhole (fuel : Nat) (self file : Obj) (s : SP ω) : Option (Except Exc Obj × SP ω) :=
  match (do checkParser self; E.getAttr file "read" : M (PW ω) Obj) s with
  | (.error e, s) => some (.error e, s)
  | (.ok reader, s) => match readLoop E self reader fuel true s with
    | none => none
    | some (.error e, s) => some (.error e, s)
    | some (.ok (), s) => some (wholeEnd E self s)
/-- The bytes of a C string: up to the first NUL -/
def cstr (l : List Nat) : List Nat := l.takeWhile (· ≠ 0)
def ascii (t : String) : List Nat := t.toList.map Char.toNat
/-- The loop of `_setevents`, :4219-4273 -/
def setNames (self target : Obj) : List Obj → M (PW ω) Unit
  | [] => return ()
  | e :: l => do
    let name ← if E.isStr e = true then do
        match ← trying (E.utf8 e) with
        | .ok b => pure (some b)
        | .error _ => pure none
      else if E.isBytes e = true then pure (some (E.chars e)) else pure none
    match name with
    | none => err (.py (.valueError "invalid events sequence"))
    | some b => do
      let n := cstr b
      if n = ascii "start" then updB target fun b => { b with startEvent := some e }
      else if n = ascii "end" then updB target fun b => { b with endEvent := some e }
      else if n = ascii "start-ns" then do updB target fun b => { b with startNsEvent := some e }; tell E self .namespaceHandler
      else if n = ascii "end-ns" then do updB target fun b => { b with endNsEvent := some e }; tell E self .namespaceHandler
      else if n = ascii "comment" then do updB target fun b => { b with commentEvent := some e }; tell E self .commentHandler
      else if n = ascii "pi" then do updB target fun b => { b with piEvent := some e }; tell E self .piHandler
      else err (.py (.valueError ("unknown event '" ++ E.shown n ++ "'")))
      setNames self target l
/-- `_elementtree_XMLParser__setevents_impl`, :4172-4277 -/
def setEvents (self queue : Obj) (events : Option Obj) : M (PW ω) Obj := do
  checkParser self
  let target ← now fun s => (getXP s self).target.getD 0
  if E.isBuilder target = false then err (typeError "event handling only supported for ElementTree.TreeBuilder targets")
  else do
    let g ← E.getAttr queue "append"
    updB target fun b => { b with eventsAppend := some g }
    updB target fun b => { b with startEvent := none, endEvent := none, startNsEvent := none, endNsEvent := none, commentEvent := none, piEvent := none }
    let events := events.getD E.none
    if events = E.none then do
      let e ← E.newStr "end"
      updB target fun b => { b with endEvent := some e }
      return E.none
    else do
      setNames E self target (← E.fast events "events must be a sequence")
      return E.none
/-- `xmlparser_version_getter`, :4286-4291 -/
def versionGetter (_self : Obj) : M (PW ω) Obj := E.newStr ("Expat " ++ toString E.version.1 ++ "." ++ toString E.version.2.1 ++ "." ++ toString E.version.2.2)
end PyLean.TextLibs.EtC
