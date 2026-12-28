import PyLean.TextLibs.Dom.Text

/-! `normalize`, `unlink`, the constructors, `cloneNode`, `importNode`, the search by name, `renameNode` and `getElementById` (Lib/xml/dom/minidom.py) -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### `Node.normalize` (:182-207) -/
/-- The body of the loop (:185-206), for a function that normalizes a child; `l` is `L`. -/
def normStep (rec_ : Nat → H → R Unit) (child : Nat) (l : List Nat) (h : H) : R (List Nat) :=
  if (h.nd child).ty = 3 then
    if (h.nd child).data = [] then
      let h := match l.getLast? with | some x => h.sNext x (h.nd child).next | none => h
      let h := match (h.nd child).next with | some n => h.sPrev n (h.nd child).prev | none => h
      (.ok l, unlinkLeaf child h)
    else match l.getLast? with
      | some node =>
        if (h.nd node).ty = (h.nd child).ty then
          let h := h.sData node ((h.nd node).data ++ (h.nd child).data)
          let h := h.sNext node (h.nd child).next
          let h := match (h.nd child).next with | some n => h.sPrev n (some node) | none => h
          (.ok l, unlinkLeaf child h)
        else (.ok (l ++ [child]), h)
      | none => (.ok (l ++ [child]), h)
  else
    if (h.nd child).ty = 1 then bnd (rec_ child h) fun _ h => (.ok (l ++ [child]), h)
    else (.ok (l ++ [child]), h)
def normLoop (rec_ : Nat → H → R Unit) : List Nat → List Nat → H → R (List Nat)
  | [], l, h => (.ok l, h)
  | c :: r, l, h => bnd (normStep rec_ c l h) fun l h => normLoop rec_ r l h
/-- `p.normalize()`; for a Childless node nothing (:997-999). The number bounds the depth. -/
def normalize : Nat → Nat → H → R Unit
  | 0, _, h => (.error outOfFuel, h)
  | n + 1, p, h =>
    if childless (h.nd p).ty then (.ok (), h) else
    bnd (normLoop (normalize n) (h.nd p).kids [] h) fun l h => (.ok (), h.sKids p l)

/-! ### `unlink` (:266-273, :434-449, :729-735, :1660-1664) -/
def each (f : Nat → H → R Unit) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | c :: r, h => bnd (f c h) fun _ h => each f r h
/-- `if self._attrs is not None: for attr in list(self._attrs.values()): attr.unlink()` -/
def unlinkAttrs (p : Nat) (h : H) : R Unit := match (h.nd p).attrs with | some l => each attrUnlink (l.map (·.2)) h | none => (.ok (), h)
def unlink : Nat → Nat → H → R Unit
  | 0, _, h => (.error outOfFuel, h)
  | n + 1, p, h =>
    if (h.nd p).ty = 2 then attrUnlink p h else
    bnd (if (h.nd p).ty = 1 then
        bnd (unlinkAttrs p h) fun _ h => (.ok (), sAttrsNS p none (sAttrs p none h))
      else if (h.nd p).ty = 9 then
        match (h.nd p).doctype with
        | some d => bnd (unlink n d h) fun _ h => (.ok (), h.upd p fun x => { x with doctype := none })
        | none => (.ok (), h)
      else (.ok (), h)) fun _ h =>
    let h := h.upd p fun x => { x with parent := none, doc := none }
    bnd (each (unlink n) (h.nd p).kids h) fun _ h =>
    let h := h.sKids p []
    (.ok (), h.upd p fun x => { x with prev := none, next := none })

/-- `Node.__exit__` (:280-281): the three arguments are not looked at, and the result is None, so an exception goes on. -/
def nodeExit (n p : Nat) (_et _ev _tb : Option Nat) (h : H) : R Unit := bnd (unlink n p h) fun _ h => (.ok (), h)

/-! ### The constructors and `Document.create*` (:1587-1594, :1687-1740) -/
def withDoc (d : Nat) (r : Nat × H) : Nat × H := (r.1, r.2.upd r.1 fun x => { x with doc := some d })
def newElement (tag : T) (ns pre : Option T) (h : H) : Nat × H := alloc { ty := 1, name := tag, ns := ns, pre := pre } h
def newDocument (h : H) : Nat × H := alloc { ty := 9, name := cs "#document" } h
def createDocumentFragment (d : Nat) (h : H) : Nat × H := withDoc d (alloc { ty := 11, name := cs "#document-fragment" } h)
def createElement (d : Nat) (tag : T) (h : H) : Nat × H := withDoc d (newElement tag none none h)
def createTextNode (d : Nat) (data : T) (h : H) : Nat × H := let (t, h) := newText 3 h; withDoc d (t, h.sData t data)
def createCDATASection (d : Nat) (data : T) (h : H) : Nat × H := let (t, h) := newText 4 h; withDoc d (t, h.sData t data)
def createComment (d : Nat) (data : T) (h : H) : Nat × H := withDoc d (alloc { ty := 8, name := cs "#comment", data := data } h)
def createProcessingInstruction (d : Nat) (target data : T) (h : H) : Nat × H := withDoc d (alloc { ty := 7, name := target, data := data } h)
def createAttribute (d : Nat) (q : T) (h : H) : R Nat :=
  let (a, h) := withDoc d (newAttr q none none none h)
  bnd (setValue a [] h) fun _ h => (.ok a, h)
def createElementNS (d : Nat) (ns : Option T) (q : T) (h : H) : Nat × H := withDoc d (newElement q ns (nssplit q).1 h)
def createAttributeNS (d : Nat) (ns : Option T) (q : T) (h : H) : R Nat :=
  let (a, h) := withDoc d (newAttr q ns (some (nssplit q).2) (nssplit q).1 h)
  bnd (setValue a [] h) fun _ h => (.ok a, h)
/-- `DocumentType(name)` with the two ids (:1330-1336, :1492-1496) -/
def createDocumentType (q : T) (pub sys : Option T) (h : H) : Nat × H := alloc { ty := 10, name := (nssplit q).2, pub := pub, sys := sys, noName := decide (q = []) } h

/-! ### `_clone_node` (:1903-1982). The nodes have no user data, and a DocumentType no entities and notations. -/
/-- `for attr in node.attributes.values(): ...` (:1915-1918) -/
def cloneAttrs (clone : Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | a :: r, h =>
    bnd (setAttributeNS clone (h.nd a).ns (h.nd a).name (h.nd a).data h) fun _ h =>
    match getAttributeNodeNS clone (keyOf h a) h with
    | none => (.error (err "AttributeError" "'NoneType' object has no attribute 'specified' and no __dict__ for setting new attributes"), h)
    | some b => cloneAttrs clone r (h.upd b fun x => { x with spec := (h.nd a).spec })
/-- `for child in node.childNodes: clone.appendChild(_clone_node(child, ...))` -/
def cloneKids (f : Nat → H → R Nat) (clone : Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | c :: r, h => bnd (f c h) fun k h => bnd (appendChild 2 clone k h) fun _ h => cloneKids f clone r h
def cloneNode_ : Nat → Nat → Bool → Nat → H → R Nat
  | 0, _, _, _, h => (.error outOfFuel, h)
  | n + 1, x, deep, d, h =>
    if (h.nd x).doc = none then (.error (noneHas "isSameNode"), h) else
    match (h.nd x).ty with
    | 1 =>
      let (c, h) := createElementNS d (h.nd x).ns (h.nd x).name h
      let h := ensure x h
      bnd (cloneAttrs c ((attrsOf h x).map (·.2)) h) fun _ h =>
      if deep = true then bnd (cloneKids (fun k h => cloneNode_ n k deep d h) c (h.nd x).kids h) fun _ h => (.ok c, h) else (.ok c, h)
    | 11 =>
      let (c, h) := createDocumentFragment d h
      if deep = true then bnd (cloneKids (fun k h => cloneNode_ n k deep d h) c (h.nd x).kids h) fun _ h => (.ok c, h) else (.ok c, h)
    | 3 => let (c, h) := createTextNode d (h.nd x).data h; (.ok c, h)
    | 4 => let (c, h) := createCDATASection d (h.nd x).data h; (.ok c, h)
    | 7 => let (c, h) := createProcessingInstruction d (h.nd x).name (h.nd x).data h; (.ok c, h)
    | 8 => let (c, h) := createComment d (h.nd x).data h; (.ok c, h)
    | 2 =>
      bnd (createAttributeNS d (h.nd x).ns (h.nd x).name h) fun c h =>
      let h := h.upd c fun y => { y with spec := true }
      bnd (setValue c (h.nd x).data h) fun _ h => (.ok c, h)
    | 10 =>
      if (h.nd x).doc = some d then (.error ⟨"AssertionError", []⟩, h) else
      let (c, h) := createDocumentType (h.nd x).name (h.nd x).pub (h.nd x).sys h
      (.ok c, h.upd c fun y => { y with doc := some d })
    | _ => (.error ⟨"NotSupportedErr", [.s (cs "Cannot clone node " ++ rep h x)]⟩, h)
/-- The loop of `Document.cloneNode` (:1673-1682) -/
def cloneDocKids (n clone : Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | x :: r, h =>
    bnd (cloneNode_ n x true clone h) fun c h =>
    let h := h.sKids clone ((h.nd clone).kids ++ [c])
    bnd (if (h.nd c).ty = 10 then
        if (h.nd clone).doctype ≠ none then (.error ⟨"AssertionError", []⟩, h) else (.ok (), h.upd clone fun y => { y with doctype := some c })
      else (.ok (), h)) fun _ h => cloneDocKids n clone r (h.sParent c (some clone))
/-- `x.cloneNode(deep)`: `Node` (:209-210), `DocumentType` (:1341-1366), `Document` (:1666-1685) -/
def cloneNode (n x : Nat) (deep : Bool) (h : H) : R (Option Nat) :=
  if (h.nd x).ty = 9 then
    if deep = false then (.ok none, h) else
    let (c, h) := newDocument h
    let h := h.upd c fun y => { y with enc := (h.nd x).enc, alone := (h.nd x).alone, ver := (h.nd x).ver }
    bnd (cloneDocKids n c (h.nd x).kids h) fun _ h => (.ok (some c), h)
  else if (h.nd x).ty = 10 then
    if (h.nd x).doc ≠ none then (.ok none, h) else
    let (c, h) := alloc { ty := 10, name := (h.nd x).name, noName := (h.nd x).noName } h
    (.ok (some c), h)
  else bnd (cloneNode_ n x deep ((h.nd x).doc.getD x) h) fun c h => (.ok (some c), h)
/-- `Document.importNode` (:1823-1828) -/
def importNode (n d x : Nat) (deep : Bool) (h : H) : R Nat :=
  if (h.nd x).ty = 9 then (.error (err "NotSupportedErr" "cannot import document nodes"), h)
  else if (h.nd x).ty = 10 then (.error (err "NotSupportedErr" "cannot import document type nodes"), h)
  else cloneNode_ n x deep d h

/-! ### Search by name (:322-337) -/
def star : T := cs "*"
def byTagLoop (h : H) (f : Nat → List Nat → Option (List Nat)) (name : T) : List Nat → List Nat → Option (List Nat)
  | [], rc => some rc
  | c :: r, rc =>
    let rc := if (h.nd c).ty = 1 ∧ (name = star ∨ (h.nd c).name = name) then rc ++ [c] else rc
    match f c rc with | none => none | some rc => byTagLoop h f name r rc
/-- `_get_elements_by_tagName_helper`; the number bounds the depth. -/
def byTag (h : H) (name : T) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | n + 1, p, rc => byTagLoop h (byTag h name n) name (h.nd p).kids rc
def byNSLoop (h : H) (f : Nat → List Nat → Option (List Nat)) (uri : Option T) (loc : T) : List Nat → List Nat → Option (List Nat)
  | [], rc => some rc
  | c :: r, rc =>
    if (h.nd c).ty = 1 then
      let rc := if (loc = star ∨ localName h c = some loc) ∧ (uri = some star ∨ (h.nd c).ns = uri) then rc ++ [c] else rc
      match f c rc with | none => none | some rc => byNSLoop h f uri loc r rc
    else byNSLoop h f uri loc r rc
/-- `_get_elements_by_tagName_ns_helper` -/
def byNS (h : H) (uri : Option T) (loc : T) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | n + 1, p, rc => byNSLoop h (byNS h uri loc n) uri loc (h.nd p).kids rc

/-! ### `Document.renameNode` (:1846-1897) -/
def renameNode (fuel d n : Nat) (ns : Option T) (name : T) (h : H) : R Nat :=
  if (h.nd n).doc ≠ some d then
    (.error ⟨"WrongDocumentErr", [.s (cs "cannot rename nodes from other documents;\nexpected " ++ rep h d ++ cs ",\nfound " ++ (match (h.nd n).doc with | some o => rep h o | none => cs "None"))]⟩, h) else
  if (h.nd n).ty ≠ 1 ∧ (h.nd n).ty ≠ 2 then (.error (err "NotSupportedErr" "renameNode() only applies to element and attribute nodes"), h) else
  let pl : Except E (Option T × Option T) :=
    if ns ≠ none then
      if 58 ∈ name then
        if (nssplit name).1 = some (cs "xmlns") ∧ ns ≠ some xmlnsURI then .error (err "NamespaceErr" "illegal use of 'xmlns' prefix")
        else .ok ((nssplit name).1, some (nssplit name).2)
      else if name = cs "xmlns" ∧ ns ≠ some xmlnsURI ∧ (h.nd n).ty = 2 then .error (err "NamespaceErr" "illegal use of the 'xmlns' attribute")
      else .ok (none, some name)
    else .ok (none, none)
  match pl with
  | .error e => (.error e, h)
  | .ok (pre, loc) =>
    if (h.nd n).ty = 2 then
      let element := (h.nd n).owner
      let isId := (h.nd n).isId
      bnd (match element with | some e => bnd (removeAttributeNode e (some n) h) fun _ h => (.ok (), h) | none => (.ok (), h)) fun _ h =>
      bnd (setPrefix n pre h) fun _ h =>
      let h := h.upd n fun x => { x with loc := some loc, ns := ns }
      let h := setName n name h
      let h := setName n name h
      match element with
      | none => (.ok n, h)
      | some e =>
        bnd (setAttributeNode e n h) fun _ h =>
        if isId = true then bnd (setIdAttributeNode fuel e (some n) h) fun _ h => (.ok n, h) else (.ok n, h)
    else (.ok n, h.upd n fun x => { x with pre := pre, loc := some loc, ns := ns, name := name })

/-! ### `Document.getElementById` (:1755-1811) without element infos -/
/-- `for attr in node.attributes.values(): if attr._is_id: ...` (:1804-1808) -/
def idAttrs (d node : Nat) (id : T) : List Nat → Option Nat → H → Option Nat × H
  | [], res, h => (res, h)
  | a :: r, res, h =>
    if (h.nd a).isId = true then
      idAttrs d node id r (if (h.nd a).data = id then some node else res) (h.upd d fun x => { x with cache := dput (h.nd a).data node x.cache })
    else idAttrs d node id r res h
def idLoop (d : Nat) (id : T) : Nat → H → R (Option Nat)
  | 0, h => (.error outOfFuel, h)
  | n + 1, h => match (h.nd d).stack with
    | none => (.ok none, h)
    | some st => match st.getLast? with
      | none => (.ok none, h)
      | some node =>
        let h := h.upd d fun x => { x with stack := some (st.dropLast ++ (h.nd node).kids.filter fun c => withKids (h.nd c).ty) }
        let (res, h) := if (h.nd node).magic ≠ 0 then let h := ensure node h; idAttrs d node id ((attrsOf h node).map (·.2)) none h else (none, h)
        match res with
        | some r => (.ok (some r), h)
        | none => idLoop d id n h
def getElementById (n d : Nat) (id : T) (h : H) : R (Option Nat) :=
  match dget id (h.nd d).cache with
  | some e => (.ok (some e), h)
  | none =>
    if (h.nd d).count = 0 then (.ok none, h) else
    match (h.nd d).stack with
    | some [] => (.ok none, h)
    | some _ => idLoop d id n h
    | none => match docElem h d with
      | some r => idLoop d id n (h.upd d fun x => { x with stack := some [r] })
      | none => (.error (noneHas "childNodes"), h.upd d fun x => { x with stack := some [] })

/-! ### `DOMImplementation.createDocument` (:1447-1490) -/
/-- `if doctype and doctype.parentNode is not None` -/
def taken (dt : Option Nat) (h : H) : Bool := match dt with | some t => (h.nd t).parent.isSome | none => false
/-- `if doctype: doc.appendChild(doctype)` -/
def addType (d : Nat) (dt : Option Nat) (h : H) : R Unit := match dt with | some t => bnd (appendChild 2 d t h) fun _ h => (.ok (), h) | none => (.ok (), h)
/-- `if doctype: doctype.parentNode = doctype.ownerDocument = doc` -/
def ownType (d : Nat) (dt : Option Nat) (h : H) : H := match dt with | some t => h.upd t fun x => { x with doc := some d, parent := some d } | none => h
def createDocument (ns : Option T) (q : Option T) (doctype : Option Nat) (h : H) : R Nat :=
  if taken doctype h = true then (.error (err "WrongDocumentErr" "doctype object owned by another DOM tree"), h) else
  let (d, h) := newDocument h
  let add := ¬ (ns = none ∧ q = none ∧ doctype = none)
  if q.getD [] = [] ∧ add then (.error (err "InvalidCharacterErr" "Element with no name"), h) else
  bnd (if add then
      let (pre, _) := nssplit (q.getD [])
      if pre = some (cs "xml") ∧ ns ≠ some (cs "http://www.w3.org/XML/1998/namespace") then (.error (err "NamespaceErr" "illegal use of 'xml' prefix"), h) else
      if full pre = true ∧ full ns = false then (.error (err "NamespaceErr" "illegal use of prefix without namespaces"), h) else
      let (e, h) := createElementNS d ns (q.getD []) h
      bnd (addType d doctype h) fun _ h =>
      bnd (appendChild 2 d e h) fun _ h => (.ok (), h)
    else (.ok (), h)) fun _ h =>
  let h := ownType d doctype h
  (.ok d, h.upd d fun x => { x with doctype := doctype })
end PyLean.TextLibs.Dom
