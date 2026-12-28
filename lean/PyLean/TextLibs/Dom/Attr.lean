import PyLean.TextLibs.Dom.Tree

/-! Attributes: `Attr`, `NamedNodeMap` and the attribute methods of `Element` (Lib/xml/dom/minidom.py:357-649, 694-963). The documents have no element infos (`_elem_info` is empty), as without a DTD. -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### Dicts in their order -/
section dict
variable {κ : Type} [DecidableEq κ]
def dget (k : κ) : List (κ × Nat) → Option Nat
  | [] => none
  | (n, v) :: r => if n = k then some v else dget k r
/-- `d[k] = v`: a key that is there keeps its place. -/
def dput (k : κ) (v : Nat) : List (κ × Nat) → List (κ × Nat)
  | [] => [(k, v)]
  | (n, w) :: r => if n = k then (n, v) :: r else (n, w) :: dput k v r
/-- `del d[k]` -/
def ddel (k : κ) : List (κ × Nat) → List (κ × Nat)
  | [] => []
  | (n, w) :: r => if n = k then r else (n, w) :: ddel k r
end dict

/-! ### Names -/
/-- `q.split(":", 1)` as `_nssplit` reads it (:1985-1990): prefix and local name -/
def nssplit (q : T) : Option T × T :=
  if 58 ∈ q then (some (q.takeWhile (· ≠ 58)), (q.dropWhile (· ≠ 58)).drop 1) else (none, q)
/-- `q.split(":", 1)[-1]` -/
def afterColon (q : T) : T := (nssplit q).2
/-- `localName` of an Element or Attr (:383-387, :720-724); for the other classes it is None (:215-217). -/
def localName (h : H) (n : Nat) : Option T :=
  let x := h.nd n
  if x.ty = 1 ∨ x.ty = 2 then (match x.loc with | some v => v | none => some (afterColon x.name)) else none
def keyOf (h : H) (a : Nat) : Key := ((h.nd a).ns, localName h a)
def xmlnsURI : T := cs "http://www.w3.org/2000/xmlns/"
/-- A text that is not empty, for a value that may be None -/
def full : Option T → Bool | some (_ :: _) => true | _ => false

def keyErr (k : T) : E := ⟨"KeyError", [.s k]⟩
def keyErrNS (k : Key) : E := ⟨"KeyError", [.p k.1 k.2]⟩
def noneHas (a : String) : E := err "AttributeError" ("'NoneType' object has no attribute '" ++ a ++ "'")

/-- A new object: it gets the next number. -/
def alloc (x : Nd) (h : H) : Nat × H := (h.top, { nd := fun j => if j = h.top then x else h.nd j, top := h.top + 1 })

/-- `Text()`, `CDATASection()` (:1035-1039) -/
def newText (ty : Nat) (h : H) : Nat × H := alloc { ty := ty, name := if ty = 3 then cs "#text" else cs "#cdata-section" } h
/-- `Attr(qName, namespaceURI, localName, prefix)` (:367-379). Its value is not set yet; here it is the empty text. -/
def newAttr (q : T) (ns : Option T) (loc : Option T) (pre : Option T) (h : H) : Nat × H :=
  let (a, h) := alloc { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some } h
  let (t, h) := newText 3 h
  (a, h.sKids a [t])

/-- `_clear_id_cache(attr.ownerElement)` if there is one -/
def clearOwner (a : Nat) (h : H) : H := match (h.nd a).owner with | some e => clearId e h | none => h
/-- `Attr._set_value` (:405-410) -/
def setValue (a : Nat) (v : T) (h : H) : R Unit :=
  let h := h.upd a fun x => { x with data := v }
  match (h.nd a).kids with
  | [] => (.error (err "IndexError" "list index out of range"), h)
  | k :: _ =>
    let h := h.upd k fun x => { x with data := v }
    let h := clearOwner a h
    (.ok (), h.upd k fun x => { x with data := v })
/-- `Attr._set_name` (:395-398) -/
def setName (a : Nat) (v : T) (h : H) : H := clearOwner a (h.upd a fun x => { x with name := v })
/-- `Attr._set_prefix` (:417-430). A None as the new name, which needs a localName None, is the empty text here. -/
def setPrefix (a : Nat) (p : Option T) (h : H) : R Unit :=
  if p = some (cs "xmlns") ∧ full (h.nd a).ns = true ∧ (h.nd a).ns ≠ some xmlnsURI then
    (.error (err "NamespaceErr" "illegal use of 'xmlns' prefix for the wrong namespace"), h) else
  let h := h.upd a fun x => { x with pre := p }
  let l := localName h a
  let new := match p with | none => l.getD [] | some p => p ++ [58] ++ l.getD (cs "None")
  (.ok (), setName a new (clearOwner a h))

/-- `Node.unlink` for a node without children (:266-273) -/
def unlinkLeaf (n : Nat) (h : H) : H := h.upd n fun x => { x with parent := none, doc := none, prev := none, next := none }
def sAttrs (e : Nat) (l : Option (List (T × Nat))) (h : H) : H := h.upd e fun x => { x with attrs := l }
def sAttrsNS (e : Nat) (l : Option (List (Key × Nat))) (h : H) : H := h.upd e fun x => { x with attrsNS := l }
/-- The part of `Attr.unlink` that takes the attribute out of its element (:439-446) -/
def unlinkOwner (a : Nat) (h : H) : R Unit := match (h.nd a).owner with
  | none => (.ok (), h)
  | some e =>
    match (h.nd e).attrs with
    | none => (.error (err "TypeError" "'NoneType' object does not support item deletion"), h)
    | some l =>
    if (dget (h.nd a).name l).isNone then (.error (keyErr (h.nd a).name), h) else
    let h := sAttrs e (some (ddel (h.nd a).name l)) h
    match (h.nd e).attrsNS with
    | none => (.error (err "TypeError" "'NoneType' object does not support item deletion"), h)
    | some m =>
    if (dget (keyOf h a) m).isNone then (.error (keyErrNS (keyOf h a)), h) else
    let h := sAttrsNS e (some (ddel (keyOf h a) m)) h
    if (h.nd a).isId = true then
      let h := h.upd a fun x => { x with isId := false }
      let h := h.upd e fun x => { x with magic := x.magic - 1 }
      match (h.nd a).doc with
      | none => (.error (noneHas "_magic_id_count"), h)
      | some d => (.ok (), h.upd d fun x => { x with count := x.count - 1 })
    else (.ok (), h)
/-- `Attr.unlink` (:434-449); ownerElement stays. -/
def attrUnlink (a : Nat) (h : H) : R Unit :=
  bnd (unlinkOwner a h) fun _ h =>
  let h := (h.nd a).kids.foldl (fun h k => unlinkLeaf k h) h
  (.ok (), h.sKids a [])

/-! ### `Element` -/
/-- `_ensure_attributes` (:715-718) -/
def ensure (e : Nat) (h : H) : H := if (h.nd e).attrs = none then sAttrsNS e (some []) (sAttrs e (some []) h) else h
def attrsOf (h : H) (e : Nat) : List (T × Nat) := (h.nd e).attrs.getD []
def attrsNSOf (h : H) (e : Nat) : List (Key × Nat) := (h.nd e).attrsNS.getD []
/-- `getAttributeNode`, `getAttributeNodeNS` (:790-798) -/
def getAttributeNode (e : Nat) (n : T) (h : H) : Option Nat := match (h.nd e).attrs with | none => none | some l => dget n l
def getAttributeNodeNS (e : Nat) (k : Key) (h : H) : Option Nat := match (h.nd e).attrsNS with | none => none | some l => dget k l
/-- `getAttribute`, `getAttributeNS` (:737-759) -/
def getAttribute (e : Nat) (n : T) (h : H) : T := match (h.nd e).attrs with
  | none => []
  | some l => match dget n l with | some a => (h.nd a).data | none => []
def getAttributeNS (e : Nat) (k : Key) (h : H) : T := match (h.nd e).attrsNS with
  | none => []
  | some l => match dget k l with | some a => (h.nd a).data | none => []
/-- `hasAttribute`, `hasAttributeNS`, `hasAttributes` (:855-868, :921-925) -/
def hasAttribute (e : Nat) (n : T) (h : H) : Bool := match (h.nd e).attrs with | none => false | some l => (dget n l).isSome
def hasAttributeNS (e : Nat) (k : Key) (h : H) : Bool := match (h.nd e).attrsNS with | none => false | some l => (dget k l).isSome
def hasAttributes (e : Nat) (h : H) : Bool := match (h.nd e).attrs with | some (_ :: _) => true | _ => false
/-- `removeAttributeNode` (:839-851) -/
def removeAttributeNode (e : Nat) (node : Option Nat) (h : H) : R Nat := match node with
  | none => (.error notFound, h)
  | some a => match (h.nd e).attrs with
    | none => (.error (err "TypeError" "'NoneType' object is not subscriptable"), h)
    | some l =>
      if (dget (h.nd a).name l).isNone then (.error notFound, h) else
      let h := clearId e h
      bnd (attrUnlink a h) fun _ h => (.ok a, h.upd a fun x => { x with doc := (h.nd e).doc })
/-- `_set_attribute_node` (:954-963) -/
def putAttr (e a : Nat) (h : H) : H :=
  let h := ensure e (clearId e h)
  let h := sAttrs e (some (dput (h.nd a).name a (attrsOf h e))) h
  let h := sAttrsNS e (some (dput (keyOf h a) a (attrsNSOf h e))) h
  h.upd a fun x => { x with owner := some e }
/-- `setAttributeNode` (:800-817), the same function as `setAttributeNodeNS` -/
def setAttributeNode (e a : Nat) (h : H) : R (Option Nat) :=
  if (h.nd a).owner ≠ none ∧ (h.nd a).owner ≠ some e then (.error (err "InuseAttributeErr" "attribute node already owned"), h) else
  let h := ensure e h
  let old1 := dget (h.nd a).name (attrsOf h e)
  bnd (match old1 with | some o => bnd (removeAttributeNode e (some o) h) fun _ h => (.ok (), h) | none => (.ok (), h)) fun _ h =>
  let old2 := dget (keyOf h a) (attrsNSOf h e)
  bnd (if old2 ≠ none ∧ old2 ≠ old1 then bnd (removeAttributeNode e old2 h) fun _ h => (.ok (), h) else (.ok (), h)) fun _ h =>
  let h := putAttr e a h
  if old1 ≠ some a then (.ok old1, h) else if old2 ≠ some a then (.ok old2, h) else (.ok none, h)
/-- `setAttribute` (:761-771); `attr.isId` is `_is_id`, as there are no element infos. -/
def setAttribute (e : Nat) (n v : T) (h : H) : R Unit := match getAttributeNode e n h with
  | none =>
    let (a, h) := newAttr n none none none h
    bnd (setValue a v h) fun _ h =>
    let h := h.upd a fun x => { x with doc := (h.nd e).doc }
    bnd (setAttributeNode e a h) fun _ h => (.ok (), h)
  | some a =>
    if v ≠ (h.nd a).data then bnd (setValue a v h) fun _ h => (.ok (), clearIf (h.nd a).isId e h)
    else (.ok (), h)
/-- `setAttributeNS` (:773-788) -/
def setAttributeNS (e : Nat) (ns : Option T) (q v : T) (h : H) : R Unit :=
  let (pre, loc) := nssplit q
  match getAttributeNodeNS e (ns, some loc) h with
  | none =>
    let (a, h) := newAttr q ns (some loc) pre h
    bnd (setValue a v h) fun _ h =>
    let h := h.upd a fun x => { x with doc := (h.nd e).doc }
    bnd (setAttributeNode e a h) fun _ h => (.ok (), h)
  | some a =>
    bnd (if v ≠ (h.nd a).data then bnd (setValue a v h) fun _ h => (.ok (), clearIf (h.nd a).isId e h) else (.ok (), h)) fun _ h =>
    if (h.nd a).pre ≠ pre then bnd (setPrefix a pre h) fun _ h => (.ok (), setName a q h) else (.ok (), h)
/-- `removeAttribute`, `removeAttributeNS` (:821-837) -/
def removeAttribute (e : Nat) (n : T) (h : H) : R Unit := match getAttributeNode e n h with
  | none => (.error notFound, h)
  | some a => bnd (removeAttributeNode e (some a) h) fun _ h => (.ok (), h)
def removeAttributeNS (e : Nat) (k : Key) (h : H) : R Unit := match getAttributeNodeNS e k h with
  | none => (.error notFound, h)
  | some a => bnd (removeAttributeNode e (some a) h) fun _ h => (.ok (), h)
/-- `_get_containing_entref` (:1206-1212) and `_get_containing_element` (:1198-1204): the next node above of that type; the number bounds the steps. -/
def above (t : Nat) (h : H) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, x => match (h.nd x).parent with
    | none => none
    | some c => if (h.nd c).ty = t then some c else above t h n c
/-- `setIdAttributeNode` (:937-946) -/
def setIdAttributeNode (n e : Nat) (a : Option Nat) (h : H) : R Unit := match a with
  | none => (.error notFound, h)
  | some a =>
    if (h.nd a).owner ≠ some e then (.error notFound, h) else
    if (above 5 h n e).isSome then (.error ⟨"NoModificationAllowedErr", []⟩, h) else
    if (h.nd a).isId = true then (.ok (), h) else
    let h := h.upd a fun x => { x with isId := true }
    let h := h.upd e fun x => { x with magic := x.magic + 1 }
    match (h.nd e).doc with
    | none => (.error (noneHas "_magic_id_count"), h)
    | some d => (.ok (), clearId e (h.upd d fun x => { x with count := x.count + 1 }))

/-! ### `NamedNodeMap`: `e.attributes`, which makes the dicts, and then the method -/
/-- `item(index)` (:505-509) for a list of values -/
def pick (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else if 0 ≤ l.length + i then l[(l.length + i).toNat]? else none
def mapItem (e : Nat) (i : Int) (h : H) : Option Nat := match pick ((attrsOf h e).map (·.1)) i with
  | some k => dget k (attrsOf h e)
  | none => none
def mapItems (e : Nat) (h : H) : List (T × T) := (attrsOf h e).map fun p => ((h.nd p.2).name, (h.nd p.2).data)
def mapItemsNS (e : Nat) (h : H) : List (Key × T) := (attrsOf h e).map fun p => (keyOf h p.2, (h.nd p.2).data)
/-- `removeNamedItem` (:598-608) -/
def removeNamedItem (e : Nat) (n : T) (h : H) : R Nat := match dget n (attrsOf h e) with
  | none => (.error notFound, h)
  | some a =>
    let h := clearId e h
    if (dget (h.nd a).name (attrsOf h e)).isNone then (.error (keyErr (h.nd a).name), h) else
    let h := sAttrs e (some (ddel (h.nd a).name (attrsOf h e))) h
    if (dget (keyOf h a) (attrsNSOf h e)).isNone then (.error (keyErrNS (keyOf h a)), h) else
    let h := sAttrsNS e (some (ddel (keyOf h a) (attrsNSOf h e))) h
    (.ok a, h.upd a fun x => { x with owner := none })
/-- `removeNamedItemNS` (:610-620) -/
def removeNamedItemNS (e : Nat) (k : Key) (h : H) : R Nat := match dget k (attrsNSOf h e) with
  | none => (.error notFound, h)
  | some a =>
    let h := clearId e h
    if (dget (keyOf h a) (attrsNSOf h e)).isNone then (.error (keyErrNS (keyOf h a)), h) else
    let h := sAttrsNS e (some (ddel (keyOf h a) (attrsNSOf h e))) h
    if (dget (h.nd a).name (attrsOf h e)).isNone then (.error (keyErr (h.nd a).name), h) else
    let h := sAttrs e (some (ddel (h.nd a).name (attrsOf h e))) h
    (.ok a, h.upd a fun x => { x with owner := none })
/-- `setNamedItem` (:622-633), and `setNamedItemNS` (:635-636), which calls it -/
def setNamedItem (e a : Nat) (h : H) : R (Option Nat) :=
  if (h.nd a).ty ≠ 2 then (.error ⟨"HierarchyRequestErr", [.s (rep h a ++ cs " cannot be child of <xml.dom.minidom.NamedNodeMap object at @?>")]⟩, h) else
  let old := dget (h.nd a).name (attrsOf h e)
  bnd (match old with | some o => attrUnlink o h | none => (.ok (), h)) fun _ h =>
  let h := sAttrs e (some (dput (h.nd a).name a (attrsOf h e))) h
  let h := sAttrsNS e (some (dput (keyOf h a) a (attrsNSOf h e))) h
  let h := h.upd a fun x => { x with owner := some e }
  (.ok old, clearId e h)
/-- `m[attname] = value` (:571-584) for a text -/
def setItemText (e : Nat) (n v : T) (h : H) : R Unit := match dget n (attrsOf h e) with
  | some a => setValue a v h
  | none =>
    let (a, h) := newAttr n none none none h
    let h := h.upd a fun x => { x with doc := (h.nd e).doc }
    bnd (setNamedItem e a h) fun _ h => setValue a v h
/-- `m[attname] = value` for an object that is no text -/
def setItemNode (e a : Nat) (h : H) : R Unit :=
  if (h.nd a).ty ≠ 2 then (.error (err "TypeError" "value must be a string or Attr object"), h)
  else bnd (setNamedItem e a h) fun _ h => (.ok (), h)
/-- `m[name]`, `m[(uri, name)]` (:564-568) -/
def mapGet (e : Nat) (n : T) (h : H) : Except E Nat := match dget n (attrsOf h e) with | some a => .ok a | none => .error (keyErr n)
def mapGetNS (e : Nat) (k : Key) (h : H) : Except E Nat := match dget k (attrsNSOf h e) with | some a => .ok a | none => .error (keyErrNS k)
/-- `del m[name]`, `del m[(uri, name)]` (:638-641) -/
def mapDel (e : Nat) (k : T ⊕ Key) (h : H) : R Unit :=
  match (match k with | .inl n => mapGet e n h | .inr k => mapGetNS e k h) with
  | .error x => (.error x, h)
  | .ok a => match (h.nd a).owner with
    | none => (.error (noneHas "nodeType"), h)
    | some o => attrUnlink a (clearId o h)

end PyLean.TextLibs.Dom
