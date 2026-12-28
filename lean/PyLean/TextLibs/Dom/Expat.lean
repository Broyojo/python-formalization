import PyLean.TextLibs.Dom.Node
import PyLean.TextLibs.Digits

/-!
Lib/xml/dom/expatbuilder.py: the callbacks of `ExpatBuilder` and `ExpatBuilderNS`, which build a document in the heap of nodes from what expat reports.

The parser is the list of its calls (`Ev`). A handler that the code sets to None or has not set yet is a flag of the state; the handlers for the start and the end of
an element, which `Rejecter` and `Skipper` put on top of each other, are a stack.
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- What a method of the user's filter does: it returns an int, or raises. -/
inductive Act | ret (v : Int) | exc (e : E)
/-- The user's filter: `whatToShow`, and its two methods, which look at a node in the heap and change nothing -/
structure Flt where
  show_ : Nat
  start : H → Nat → Act
  acc : H → Nat → Act
/-- The options that the builder reads (`xmlbuilder.Options`) -/
structure Opt where
  ns : Bool := true
  nsDecls : Bool := true
  entities : Bool := true
  white : Bool := true
  cdata : Bool := true
  comments : Bool := true
  flt : Option Flt := none

/-- `ElementInfo`: the attributes that the DTD declares (name, type, default, required) and the content model, of which only the type is read (`model[0]`) -/
structure Info where
  attrs : List (T × T × Option T × Bool) := []
  model : Option Nat := none
  deriving DecidableEq, Repr
/-- An Entity or Notation of the DocumentType; `value` is the text of the child of an internal entity. -/
structure Decl where
  name : T
  pub : Option T
  sys : Option T
  nota : Option T := none
  value : Option T := none
  deriving DecidableEq, Repr

/-- The builder. `crut`: the Rejecters (false) and Skippers (true) in place with their `_level`, the last one first; `first`: StartElementHandler below them is still first_element_handler; `finE`: `_finish_end_element` is `id`. `live`: `_parser` is a parser and not None. `ents`, `nots`: the entities and notations of the DocumentType of the document. The other flags: the handler is set. -/
structure B where
  h : H
  doc : Nat
  cur : Option Nat
  info : List (T × Info) := []
  cd : Bool := false
  cont : Bool := false
  nsq : List (Option T × Option T) := []
  ents : List Decl := []
  nots : List Decl := []
  first : Bool := true
  crut : List (Bool × Nat) := []
  finE : Bool := false
  pi : Bool := true
  com : Bool := true
  chars : Bool := true
  cds : Bool := true
  ent : Bool := true
  nota : Bool := true
  endDt : Bool := false
  live : Bool := false

inductive Ev
  | xmlDecl (ver enc : Option T) (alone : Int)
  | startDt (name : T) (sys pub : Option T) (sub : Bool)
  | endDt
  | entity (name : T) (param : Bool) (value sys pub nota : Option T)
  | notation (name : T) (sys pub : Option T)
  | elDecl (name : T) (ctype : Nat)
  | attDecl (elem name type : T) (dflt : Option T) (req : Bool)
  | nsDecl (pre uri : Option T)
  | start (name : T) (attrs : List (T × T))
  | stop (name : T)
  | text (d : T)
  | cdOn
  | cdOff
  | com (d : T)
  | pi (target data : T)
  /-- expat ends the parse with an error -/
  | bad (e : E)

abbrev S := Except E Unit × B
def ok (s : B) : S := (.ok (), s)
def fail (e : E) (s : B) : S := (.error e, s)
/-- One thing after another, unless it raises -/
def andThen (r : S) (f : B → S) : S := match r with | (.ok (), s) => f s | (.error e, s) => (.error e, s)
/-- An operation on the heap, as a step of the builder -/
def lift (r : R α) (s : B) : S := (r.1.map fun _ => (), { s with h := r.2 })
def escape : E := ⟨"ParseEscape", []⟩

/-! ### The filter (:454-512) -/
/-- `_nodetype_mask[node.nodeType]`: SHOW_ELEMENT is 1, and so on. -/
def mask (ty : Nat) : Nat := 2 ^ (ty - 1)
/-- `ValueError("...() returned illegal value: " + repr(val))`; for a long int it is `repr` that raises. -/
def illegal (which : String) (v : Int) : E := if Long v then ⟨"ValueError", [.s (cs limitMsg)]⟩ else err "ValueError" (which ++ "() returned illegal value: " ++ toString v)
/-- `FilterVisibilityController.startContainer` (:464-475) -/
def ctlStart (f : Flt) (n : Nat) (h : H) : Except E Int :=
  if f.show_ &&& mask (h.nd n).ty ≠ 0 then match f.start h n with
    | .exc e => .error e
    | .ret v => if v = 4 then .error escape else if v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 then .error (illegal "startContainer" v) else .ok v
  else .ok 1
/-- `for child in node.childNodes[:]: parent.appendChild(child)` -/
def moveAll (n p : Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | k :: r, h => bnd (appendChild n p k h) fun _ h => moveAll n p r h
/-- `FilterVisibilityController.acceptNode` (:477-495) for a node with a parent; it gives 1 or 2. -/
def ctlAccept (f : Flt) (n : Nat) (h : H) : R Int :=
  if f.show_ &&& mask (h.nd n).ty ≠ 0 then match f.acc h n with
    | .exc e => (.error e, h)
    | .ret v =>
      if v = 4 then (.error escape, h) else
      if v = 3 then match (h.nd n).kids, (h.nd n).parent with
        | [], _ => (.ok 2, h)
        | _, none => (.error (noneHas "appendChild"), h)
        | l, some p => bnd (moveAll 2 p l h) fun _ h => (.ok 2, h) else
      if v ≠ 1 ∧ v ≠ 2 then (.error (illegal "acceptNode" v), h) else (.ok v, h)
  else (.ok 1, h)

/-! ### The nodes -/
/-- `_append_child(self.curNode, node)` -/
def put (n : Nat) (s : B) : S := match s.cur with
  | none => fail (noneHas "childNodes") s
  | some c => ok { s with h := appendRaw c n s.h }
/-- `if self._filter and self._filter.acceptNode(node) == FILTER_REJECT: self.curNode.removeChild(node)` -/
def judge (o : Opt) (n : Nat) (s : B) : S := match o.flt with
  | none => ok s
  | some f => match ctlAccept f n s.h with
    | (.error e, h) => fail e { s with h := h }
    | (.ok v, h) => if v = 2 then match s.cur with
        | none => fail (noneHas "removeChild") { s with h := h }
        | some c => lift (removeChild c n h) { s with h := h }
      else ok { s with h := h }
/-- `pi_handler` (:266-270) -/
def onPi (o : Opt) (t d : T) (s : B) : S :=
  let (n, h) := createProcessingInstruction s.doc t d s.h
  andThen (put n { s with h := h }) (judge o n)
/-- `comment_handler` (:327-331) -/
def onCom (o : Opt) (d : T) (s : B) : S :=
  let (n, h) := createComment s.doc d s.h
  andThen (put n { s with h := h }) (judge o n)
def last (s : B) : Option Nat := match s.cur with | none => none | some c => (s.h.nd c).kids.getLast?
/-- `node = minidom.Text(); node.data = data; node.ownerDocument = self.document` -/
def text (d : T) (s : B) : S :=
  let (n, h) := newText 3 s.h
  let h := h.sData n d
  put n { s with h := h.upd n fun x => { x with doc := some s.doc } }
/-- `character_data_handler` (:292-301) -/
def onText (d : T) (s : B) : S := match last s with
  | some l => if (s.h.nd l).ty = 3 then ok { s with h := s.h.sData l ((s.h.nd l).data ++ d) } else text d s
  | none => text d s
/-- `character_data_handler_cdata` (:272-290) -/
def onTextC (d : T) (s : B) : S :=
  if s.cd = true then
    let new := fun (s : B) =>
      let (n, h) := createCDATASection s.doc d s.h
      put n { s with h := h, cont := true }
    if s.cont = true then match last s with
      | none => fail (err "IndexError" "list index out of range") s
      | some l => if (s.h.nd l).ty = 4 then lift (appendData l d s.h) s else new s
    else new s
  else onText d s

/-! ### Names and attributes -/
/-- `name.split(' ')` -/
def splitSp : T → List T
  | [] => [[]]
  | c :: t => if c = 32 then [] :: splitSp t else match splitSp t with
    | s :: l => (c :: s) :: l
    | [] => [[c]]
/-- `_parse_ns_name` (:115-131): uri, local name, prefix, qualified name; `_intern` gives the text itself. -/
def nsName (name : T) : Except E (T × T × Option T × T) := match splitSp name with
  | [u, l, p] => .ok (u, l, some p, p ++ cs ":" ++ l)
  | [u, l] => .ok (u, l, none, l)
  | _ => .error ⟨"ValueError", [.s (cs "Unsupported syntax: spaces in URIs not supported: " ++ UnicodeObj.unicodeRepr name)]⟩
/-- An Attr with its value and document, put into the element by `_set_attribute_node` (:356-363, :749-761) -/
def addAttr (d e : Nat) (q : T) (ns loc pre : Option T) (v : T) (h : H) : R Unit :=
  let (a, h) := newAttr q ns loc pre h
  bnd (setValue a v h) fun _ h => (.ok (), putAttr e a (h.upd a fun x => { x with doc := some d }))
/-- `a.value = None` for the Attr a, whose Text has the next number -/
def noteNone (a : Nat) (h : H) : H := (h.upd a fun x => { x with nul := true }).upd (a + 1) fun x => { x with nul := true }
/-- The same for the URI of a namespace declaration, which is None for `xmlns=""`. That the value is None is noted last; nothing in between looks at it. -/
def addAttrU (d e : Nat) (q : T) (ns loc pre : Option T) (v : Option T) (h : H) : R Unit := match v with
  | some v => addAttr d e q ns loc pre v h
  | none => bnd (addAttr d e q ns loc pre [] h) fun _ g => (.ok (), noteNone h.top g)
/-- `for i in range(0, len(attributes), 2)` of ExpatBuilder.start_element_handler (:355-363) -/
def attrs0 (d e : Nat) : List (T × T) → H → R Unit
  | [], h => (.ok (), h)
  | (n, v) :: r, h => bnd (addAttr d e n none none none v h) fun _ h => attrs0 d e r h
/-- The namespace declarations as attributes (:749-761) -/
def attrsD (d e : Nat) : List (Option T × Option T) → H → R Unit
  | [], h => (.ok (), h)
  | (p, u) :: r, h =>
    bnd (match p with
      | some (c :: p) => addAttrU d e (cs "xmlns:" ++ c :: p) (some xmlnsURI) (some (c :: p)) (some (cs "xmlns")) u h
      | _ => addAttrU d e (cs "xmlns") (some xmlnsURI) (some (cs "xmlns")) none u h) fun _ h => attrsD d e r h
/-- `a.ownerDocument = ..; a.value = value; a.ownerElement = node`, after the two dicts have it (:767-780) -/
def addAttrN (d e : Nat) (q : T) (ns loc pre : Option T) (v : T) (h : H) : R Unit :=
  let (a, h) := newAttr q ns loc pre h
  let h := sAttrs e (some (dput q a (attrsOf h e))) h
  let h := sAttrsNS e (some (dput (ns, loc) a (attrsNSOf h e))) h
  let h := h.upd a fun x => { x with doc := some d }
  bnd (setValue a v h) fun _ h => (.ok (), h.upd a fun x => { x with owner := some e })
def attrsN (d e : Nat) : List (T × T) → H → R Unit
  | [], h => (.ok (), h)
  | (n, v) :: r, h =>
    bnd (if 32 ∈ n then match nsName n with
        | .ok (u, l, p, q) => addAttrN d e q (some u) (some l) p v h
        | .error x => (.error x, h)
      else addAttrN d e n none (some n) none v h) fun _ h => attrsN d e r h

/-! ### Elements -/
/-- `_finish_start_element` with a filter (:367-385); without one it is `id`. -/
def finStart (o : Opt) (e : Nat) (s : B) : S := match o.flt with
  | none => ok s
  | some f =>
    if docElem s.h s.doc = some e then ok s else
    match ctlStart f e s.h with
    | .error x => fail x s
    | .ok v =>
      if v = 1 then ok s else
      let s := if v = 2 then { s with crut := (false, 0) :: s.crut, pi := false, com := false, chars := false, cds := false } else { s with crut := (true, 0) :: s.crut }
      let p := (s.h.nd e).parent
      let s := { s with cur := p }
      match p with
      | none => fail (noneHas "removeChild") s
      | some p => andThen (lift (removeChild p e s.h) s) fun s => lift (unlink (s.h.top + 1) e s.h) s
/-- `ExpatBuilder.start_element_handler` (:350-365) -/
def el0 (o : Opt) (name : T) (attrs : List (T × T)) (s : B) : S :=
  let (e, h) := createElement s.doc name s.h
  andThen (put e { s with h := h }) fun s =>
  let s := { s with cur := some e }
  andThen (lift (attrs0 s.doc e attrs s.h) s) fun s =>
  if docElem s.h s.doc = some e then ok s else finStart o e s
/-- `Namespaces.start_element_handler` (:735-780) -/
def elN (name : T) (attrs : List (T × T)) (s : B) : S :=
  match (if 32 ∈ name then (nsName name).map fun (u, _, p, q) => (some u, p, q) else .ok (none, none, name) : Except E (Option T × Option T × T)) with
  | .error x => fail x s
  | .ok (u, p, q) =>
    let (e, h) := newElement q u p s.h
    let h := h.upd e fun x => { x with doc := some s.doc }
    andThen (put e { s with h := h }) fun s =>
    let s := { s with cur := some e }
    andThen (lift (attrsD s.doc e s.nsq s.h) s) fun s =>
    let s := { s with nsq := [] }
    if attrs = [] then ok s else lift (attrsN s.doc e attrs (ensure e s.h)) s
/-- `first_element_handler` (:344-348) and the handler that it puts in its place -/
def elBase (o : Opt) (name : T) (attrs : List (T × T)) (s : B) : S :=
  let s := if s.first = true then { s with first := false, finE := s.finE || (o.flt.isNone && s.info.isEmpty) } else s
  if o.ns = true then elN name attrs s else el0 o name attrs s
/-- StartElementHandler: Rejecter's (:540-541), Skipper's (:556-560), or the builder's. A new crutch that the old handler puts in place goes on top. -/
def onStart (o : Opt) (name : T) (attrs : List (T × T)) : List (Bool × Nat) → B → S
  | [], s => elBase o name attrs { s with crut := [] }
  | (false, l) :: r, s => ok { s with crut := (false, l + 1) :: r }
  | (true, l) :: r, s =>
    let c := s.cur
    andThen (onStart o name attrs r s) fun s =>
    let up := if s.cur ≠ c then l + 1 else l
    let k := s.crut.length - r.length
    ok { s with crut := s.crut.take k ++ (true, up) :: s.crut.drop k }

/-- `ElementInfo.isElementContent` (:88-94): there is a model, and its type is neither ANY (2) nor MIXED (3). -/
def Info.elContent (i : Info) : Bool := match i.model with | some t => t != 2 && t != 3 | none => false
def isWs (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13
/-- `for child in L: node.removeChild(child)` -/
def dropAll (e : Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | k :: r, h => bnd (removeChild e k h) fun _ h => dropAll e r h
/-- `_handle_white_text_nodes` (:406-422) -/
def dropWhite (o : Opt) (e : Nat) (i : Info) (h : H) : R Unit :=
  if o.white = true ∨ i.elContent = false then (.ok (), h) else
  dropAll e ((h.nd e).kids.filter fun k => (h.nd k).ty == 3 && (h.nd k).data.all isWs) h
def getInfo (n : T) : List (T × Info) → Option Info
  | [] => none
  | (m, i) :: r => if m = n then some i else getInfo n r
def setInfo (n : T) (i : Info) : List (T × Info) → List (T × Info)
  | [] => [(n, i)]
  | (m, j) :: r => if m = n then (m, i) :: r else (m, j) :: setInfo n i r
/-- `_finish_end_element` (:395-404) -/
def finEnd (o : Opt) (e : Nat) (s : B) : S :=
  if s.finE = true then ok s else
  andThen (match getInfo (s.h.nd e).name s.info with | some i => lift (dropWhite o e i s.h) s | none => ok s) fun s =>
  match o.flt with
  | none => ok s
  | some f =>
    if docElem s.h s.doc = some e then ok s else
    match ctlAccept f e s.h with
    | (.error x, h) => fail x { s with h := h }
    | (.ok v, h) =>
      let s := { s with h := h }
      if v ≠ 2 then ok s else match s.cur with
      | none => fail (noneHas "removeChild") s
      | some c => andThen (lift (removeChild c e s.h) s) fun s => lift (unlink (s.h.top + 1) e s.h) s
def asrt (m : Option String) : E := ⟨"AssertionError", (m.map fun m => Arg.s (cs m)).toList⟩
/-- `end_element_handler` (:390-393) and `Namespaces.end_element_handler` (:788-802) -/
def stopBase (o : Opt) (name : T) (s : B) : S := match s.cur with
  | none => fail (noneHas "parentNode") s
  | some e =>
    let x := s.h.nd e
    let go := finEnd o e { s with cur := x.parent }
    if o.ns = false then go else
    if 32 ∈ name then match nsName name with
      | .error x => fail x s
      | .ok (u, l, p, _) => if x.ns = some u ∧ localName s.h e = some l ∧ x.pre = p then go else fail (asrt (some "element stack messed up! (namespace)")) s
    else if x.name ≠ name then fail (asrt (some "element stack messed up - bad nodeName")) s
    else if x.ns ≠ none then fail (asrt (some "element stack messed up - bad namespaceURI")) s else go
/-- EndElementHandler: Rejecter's (:543-551), Skipper's (:562-571), or the builder's -/
def onStop (o : Opt) (name : T) : List (Bool × Nat) → B → S
  | [], s => stopBase o name { s with crut := [] }
  | (false, 0) :: r, s => ok { s with crut := r, pi := true, com := o.comments, chars := true, cds := o.cdata, ent := o.entities, nota := true }
  | (false, l + 1) :: r, s => ok { s with crut := (false, l) :: r }
  | (true, 0) :: r, s => ok { s with crut := r }
  | (true, l + 1) :: r, s => andThen (onStop o name r s) fun s => ok { s with crut := (true, l) :: s.crut }

/-! ### The document type -/
/-- `start_doctype_decl_handler` (:238-257) -/
def onStartDt (o : Opt) (name : T) (sys pub : Option T) (sub : Bool) (s : B) : S :=
  let (d, h) := createDocumentType name pub sys s.h
  let h := h.upd d fun x => { x with doc := some s.doc }
  let h := appendRaw s.doc d h
  let h := h.upd s.doc fun x => { x with doctype := some d }
  let s := { s with h := h }
  andThen (match o.flt with
    | none => ok s
    | some f => match ctlAccept f d s.h with
      | (.error x, h) => fail x { s with h := h }
      | (.ok v, h) => if v = 2 then
          ok { s with h := (h.upd s.doc fun x => { x with doctype := none, kids := x.kids.dropLast }), ent := false, nota := false }
        else ok { s with h := h }) fun s =>
  if sub = true then ok { s with com := false, pi := false, endDt := true, ents := [], nots := [] } else ok s
/-- `end_doctype_decl_handler` (:259-264) -/
def onEndDt (o : Opt) (s : B) : S := ok { s with com := s.com || o.comments, pi := true, finE := s.finE || (s.info.isEmpty && o.flt.isNone) }
/-- The Entity or Notation as a node that the filter is shown. Without a filter nobody sees it before it is in its list, and the model makes no node. -/
def declNode (ty : Nat) (d : Decl) (doc : Nat) (h : H) : Nat × H :=
  let (n, h) := alloc { ty := ty, name := d.name, pub := d.pub, sys := d.sys, doc := some doc } h
  match d.value with
  | none => (n, h)
  | some v => let (t, h) := createTextNode doc v h; (n, h.sKids n [t])
def hasDt (s : B) : Bool := (s.h.nd s.doc).doctype.isSome
/-- `entity_decl_handler` (:303-319) -/
def onEntity (o : Opt) (d : Decl) (param : Bool) (s : B) : S :=
  if param = true ∨ o.entities = false then ok s else
  if hasDt s = false then fail (noneHas "entities") s else
  match o.flt with
  | none => ok { s with ents := s.ents ++ [d] }
  | some f =>
    let (n, h) := declNode 6 d s.doc s.h
    match ctlAccept f n h with
    | (.error x, h) => fail x { s with h := h, ents := s.ents ++ [d] }
    | (.ok v, h) => if v = 2 then ok { s with h := h } else ok { s with h := h, ents := s.ents ++ [d] }
/-- `notation_decl_handler` (:321-325): the test is for FILTER_ACCEPT. -/
def onNotation (o : Opt) (d : Decl) (s : B) : S :=
  if hasDt s = false then fail (noneHas "notations") s else
  match o.flt with
  | none => ok { s with nots := s.nots ++ [d] }
  | some f =>
    let (n, h) := declNode 12 d s.doc s.h
    match ctlAccept f n h with
    | (.error x, h) => fail x { s with h := h, nots := s.nots ++ [d] }
    | (.ok v, h) => if v = 1 then ok { s with h := h } else ok { s with h := h, nots := s.nots ++ [d] }
/-- `element_decl_handler` (:424-430) -/
def onElDecl (name : T) (ctype : Nat) (s : B) : S := match getInfo name s.info with
  | none => ok { s with info := setInfo name { model := some ctype } s.info }
  | some i => if i.model ≠ none then fail (asrt none) s else ok { s with info := setInfo name { i with model := some ctype } s.info }
/-- `attlist_decl_handler` (:432-438) -/
def onAttDecl (elem name type : T) (dflt : Option T) (req : Bool) (s : B) : S :=
  let i := (getInfo elem s.info).getD {}
  ok { s with info := setInfo elem { i with attrs := i.attrs ++ [(name, type, dflt, req)] } s.info }
/-- `xml_decl_handler` (:440-448) -/
def onXmlDecl (ver enc : Option T) (alone : Int) (s : B) : S :=
  ok { s with h := s.h.upd s.doc fun x => { x with ver := ver, enc := enc, alone := if alone ≥ 0 then some (alone ≠ 0) else x.alone } }

/-- One call of the parser -/
def on (o : Opt) (ev : Ev) (s : B) : S := match ev with
  | .xmlDecl v e a => onXmlDecl v e a s
  | .startDt n y p b => onStartDt o n y p b s
  | .endDt => if s.endDt = true then onEndDt o s else ok s
  | .entity n b v y p t => if s.ent = true then onEntity o ⟨n, p, y, t, v⟩ b s else ok s
  | .notation n y p => if s.nota = true then onNotation o ⟨n, p, y, none, none⟩ s else ok s
  | .elDecl n t => onElDecl n t s
  | .attDecl e n t d r => onAttDecl e n t d r s
  | .nsDecl p u => if o.ns = true ∧ o.nsDecls = true then ok { s with nsq := s.nsq ++ [(p, u)] } else ok s
  | .start n l => onStart o n l s.crut s
  | .stop n => onStop o n s.crut s
  | .text d => if s.chars = true then (if o.cdata = true then onTextC d s else onText d s) else ok s
  | .cdOn => if s.cds = true then ok { s with cd := true, cont := false } else ok s
  | .cdOff => if s.cds = true then ok { s with cd := false, cont := false } else ok s
  | .com d => if s.com = true then onCom o d s else ok s
  | .pi t d => if s.pi = true then onPi o t d s else ok s
  | .bad e => fail e s
/-- `parser.Parse(...)`: the calls one after another, up to one that raises -/
def run (o : Opt) : List Ev → B → S
  | [], s => ok s
  | e :: r, s => andThen (on o e s) (run o r)
/-! ### The life of a builder (:138-196, :217-236) -/
/-- `Namespaces._initNamespaces` (:713-716) -/
def initNs (s : B) : B := { s with nsq := [] }
/-- `ExpatBuilder.reset` (:167-173). The table `_elem_info` and the entities and notations are those of the new Document. -/
def reset0 (s : B) : B :=
  let (d, h) := newDocument s.h
  { s with h := h, doc := d, cur := some d, info := [], ents := [], nots := [], cd := false }
/-- `reset` of the class: `ExpatBuilderNS.reset` (:808-810) calls `_initNamespaces` too. -/
def reset (o : Opt) (s : B) : B := if o.ns = true then initNs (reset0 s) else reset0 s
/-- `install` (:175-196, :724-729): each handler is set, or left as it is; those of a new parser are None. -/
def install (o : Opt) (s : B) : B :=
  { s with first := true, crut := [], pi := true, ent := if o.entities = true then true else s.ent, nota := true, com := if o.comments = true then true else s.com, cds := if o.cdata = true then true else s.cds, chars := true }
/-- `getParser` (:156-165) -/
def getParser (o : Opt) (s : B) : B :=
  if s.live = true then s else install o { s with live := true, crut := [], pi := false, com := false, chars := false, cds := false, ent := false, nota := false, endDt := false }
/-- `ExpatBuilder(options)` and `ExpatBuilderNS(options)` (:138-150). Without a filter `_finish_start_element` is `id`: that is `finStart`. -/
def new (o : Opt) (h : H) : B := reset o { h := h, doc := 0, cur := none }

/-! ### `InternalSubsetExtractor` (:853-895) -/
/-- The calls of its parser: it has handlers for the start of the DOCTYPE and of an element, and from a DOCTYPE with brackets on for all other text and for the end of the DOCTYPE. -/
inductive XEv
  | startDt (sub : Bool)
  | default (t : T)
  | endDt
  | start
  | bad (e : E)
/-- The field `subset`: None, a list of texts, or the text -/
inductive Sub | none | parts (l : List T) | text (t : T)
  deriving DecidableEq
/-- `s.replace('\r\n', '\n')` -/
def crlf : T → T
  | 13 :: 10 :: r => 10 :: crlf r
  | c :: r => c :: crlf r
  | [] => []
/-- One call; the Bool says that the two handlers which `start_doctype_decl_handler` sets are there. -/
def onX (e : XEv) (x : Bool × Sub) : Except E Unit × (Bool × Sub) := match e with
  | .startDt true => (.ok (), (true, .parts []))
  | .startDt false => (.error escape, x)
  | .default t => if x.1 = true then match x.2 with | .parts l => (.ok (), (true, .parts (l ++ [t]))) | _ => (.ok (), x) else (.ok (), x)
  | .endDt => if x.1 = true then match x.2 with | .parts l => (.error escape, (true, .text ((crlf l.flatten).map fun c => if c = 13 then 10 else c))) | _ => (.error escape, x) else (.ok (), x)
  | .start => (.error escape, x)
  | .bad e => (.error e, x)
def runX : List XEv → Bool × Sub → Except E Unit × (Bool × Sub)
  | [], x => (.ok (), x)
  | e :: r, x => match onX e x with | (.ok (), x) => runX r x | (.error e, x) => (.error e, x)
/-- `parseString` (:869-873): `ExpatBuilder.parseString` with its own `except ParseEscape`; there is no document type in its document, so its `_setup_subset` does nothing. -/
def extract (evs : List XEv) (sub : Sub) : Except E Unit × Sub := match runX evs (false, sub) with
  | (.ok (), x) => (.ok (), x.2)
  | (.error e, x) => (if e = escape then .ok () else .error e, x.2)

/-! ### `parseString` (:217-236) -/
/-- `_setup_subset`: a new extractor gets the same text; `xs` are the calls that its parser makes. A list of texts in place of a text would need a DOCTYPE without an end, where expat has raised. -/
def setupSubset (xs : List XEv) (s : B) : S := match (s.h.nd s.doc).doctype with
  | none => ok s
  | some d => match extract xs .none with
    | (.error e, _) => fail e s
    | (.ok (), .parts _) => fail outOfFuel s
    | (.ok (), .none) => ok { s with h := s.h.upd d fun x => { x with sub := none } }
    | (.ok (), .text t) => ok { s with h := s.h.upd d fun x => { x with sub := some t } }
/-- What the caller gets: the Document, with its table of the DTD, its entities and its notations -/
structure Got where
  doc : Nat
  info : List (T × Info)
  ents : List Decl
  nots : List Decl
def got (s : B) : Got := ⟨s.doc, s.info, s.ents, s.nots⟩
/-- `doc = self.document; self.reset(); self._parser = None; return doc` -/
def finish (o : Opt) (s : B) : Except E Got × B := (.ok (got s), { reset o s with live := false })
/-- `ExpatBuilder.parseString` of any builder; `evs` are the calls of its parser, `xs` those of the extractor's. A ParseEscape stops both the parse and `_setup_subset`. -/
def parseString (o : Opt) (evs : List Ev) (xs : List XEv) (s : B) : Except E Got × B :=
  match andThen (run o evs (getParser o s)) (setupSubset xs) with
  | (.ok (), s) => finish o s
  | (.error e, s) => if e = escape then finish o s else (.error e, s)

end PyLean.TextLibs.Dom.Xb
