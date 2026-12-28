import PyLean.TextLibs.Dom.Heap

/-! The operations on the tree (Lib/xml/dom/minidom.py): `Node`, `Childless`, `Entity` and `Document` -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- `Node.removeChild` (:166-180) -/
def nodeRemove (p c : Nat) (h : H) : R Nat :=
  if c ∉ (h.nd p).kids then (.error notFound, h) else
  let h := h.sKids p ((h.nd p).kids.erase c)
  let h := h.oPrev (h.nd c).next (h.nd c).prev
  let h := h.oNext (h.nd c).prev (h.nd c).next
  let h := (h.sNext c none).sPrev c none
  let h := clearIf (withKids (h.nd c).ty) p h
  (.ok c, h.sParent c none)

/-- `Document._get_documentElement` (:1655-1658): the first Element among the children -/
def docElem (h : H) (p : Nat) : Option Nat := (h.nd p).kids.find? fun c => (h.nd c).ty == 1

/-- `Document.removeChild` (:1643-1653); `documentElement` cannot be set. -/
def docRemove (p c : Nat) (h : H) : R Nat :=
  if c ∉ (h.nd p).kids then (.error notFound, h) else
  let h := h.sKids p ((h.nd p).kids.erase c)
  let h := (h.sNext c none).sPrev c none
  let h := h.sParent c none
  if docElem h p = some c then (.error (err "NoModificationAllowedErr" "attempt to modify read-only attribute 'documentElement'"), h)
  else (.ok c, h)

/-- The classes that are Childless -/
def childless (t : Nat) : Bool := t == 3 || t == 4 || t == 7 || t == 8 || t == 10 || t == 12
/-- `raise cls(self.nodeName + m)`; the nodeName None of a DocumentType without a name makes the sum fail -/
def noKids (h : H) (p : Nat) (cls m : String) : E := if (h.nd p).noName = true then err "TypeError" "unsupported operand type(s) for +: 'NoneType' and 'str'" else ⟨cls, [.s ((h.nd p).name ++ cs m)]⟩

/-- `p.removeChild(c)`: the method of the class of p; `Childless.removeChild` (:993-995), `Entity.removeChild` (:1414-1416) -/
def removeChild (p c : Nat) (h : H) : R Nat :=
  if (h.nd p).ty = 9 then docRemove p c h
  else if childless (h.nd p).ty then (.error (noKids h p "NotFoundErr" " nodes do not have children"), h)
  else if (h.nd p).ty = 6 then (.error (err "HierarchyRequestErr" "cannot remove children from an entity node"), h)
  else nodeRemove p c h

/-- `if node.parentNode is not None: node.parentNode.removeChild(node)` -/
def leave (c : Nat) (h : H) : R Unit := match (h.nd c).parent with
  | none => (.ok (), h)
  | some q => bnd (removeChild q c h) fun _ h => (.ok (), h)

/-- `_append_child` (:288-296) -/
def appendRaw (p c : Nat) (h : H) : H :=
  let h := match (h.nd p).kids.getLast? with
    | some last => (h.sPrev c (some last)).sNext last (some c)
    | none => h
  (h.sKids p ((h.nd p).kids ++ [c])).sParent c (some p)

/-- `Node.appendChild` for a node that is no fragment (:123-132) -/
def appendOne (p c : Nat) (h : H) : R Nat :=
  if (h.nd c).ty ∉ childTypes (h.nd p).ty then (.error (cannot h c p), h) else
  let h := clearIf (withKids (h.nd c).ty) p h
  bnd (leave c h) fun _ h => (.ok c, (appendRaw p c h).sNext c none)

/-- `for c in tuple(node.childNodes): f(c)` -/
def eachKid (f : Nat → H → R Nat) : List Nat → H → R Unit
  | [], h => (.ok (), h)
  | c :: r, h => bnd (f c h) fun _ h => eachKid f r h

def outOfFuel : E := ⟨"model fuel", []⟩
/-- `p.appendChild(c)`: `Node.appendChild` (:117-132), `Document.appendChild` (:1627-1641), `Childless.appendChild` (:982-984), `Entity.appendChild` (:1406-1408). The number bounds the nesting of fragments. -/
def appendChild : Nat → Nat → Nat → H → R Nat
  | 0, _, _, h => (.error outOfFuel, h)
  | n + 1, p, c, h =>
    if childless (h.nd p).ty then (.error (noKids h p "HierarchyRequestErr" " nodes cannot have children"), h)
    else if (h.nd p).ty = 6 then (.error (err "HierarchyRequestErr" "cannot append children to an entity node"), h)
    else if (h.nd p).ty = 9 then
      if (h.nd c).ty ∉ childTypes 9 then (.error (cannot h c p), h) else
      bnd (leave c h) fun _ h =>
      if (h.nd c).ty = 1 ∧ (docElem h p).isSome then (.error (err "HierarchyRequestErr" "two document elements disallowed"), h)
      else if (h.nd c).ty = 11 then bnd (eachKid (appendChild n p) (h.nd c).kids h) fun _ h => (.ok c, h)
      else appendOne p c h
    else if (h.nd c).ty = 11 then bnd (eachKid (appendChild n p) (h.nd c).kids h) fun _ h => (.ok c, h)
    else appendOne p c h

/-- `Node.insertBefore` with a reference node, for a node that is no fragment (:91-95, :99-115) -/
def insertOne (p c r : Nat) (h : H) : R Nat :=
  if (h.nd c).ty ∉ childTypes (h.nd p).ty then (.error (cannot h c p), h) else
  bnd (leave c h) fun _ h =>
  if r ∉ (h.nd p).kids then (.error notFound, h) else
  let index := (h.nd p).kids.idxOf r
  let h := clearIf (withKids (h.nd c).ty) p h
  let h := h.sKids p ((h.nd p).kids.insertIdx index c)
  let h := (h.sNext c (some r)).sPrev r (some c)
  let h := if index ≠ 0 then
      match (h.nd p).kids[index - 1]? with
      | some node => (h.sNext node (some c)).sPrev c (some node)
      | none => h
    else h.sPrev c none
  (.ok c, h.sParent c (some p))

/-- `p.insertBefore(c, r)`: `Node.insertBefore` (:85-115), `Childless.insertBefore` (:989-991), `Entity.insertBefore` (:1410-1412) -/
def insertBefore : Nat → Nat → Nat → Option Nat → H → R Nat
  | 0, _, _, _, h => (.error outOfFuel, h)
  | n + 1, p, c, r, h =>
    if childless (h.nd p).ty then (.error (noKids h p "HierarchyRequestErr" " nodes do not have children"), h)
    else if (h.nd p).ty = 6 then (.error (err "HierarchyRequestErr" "cannot insert children below an entity node"), h)
    else if (h.nd c).ty = 11 then bnd (eachKid (fun c => insertBefore n p c r) (h.nd c).kids h) fun _ h => (.ok c, h)
    else match r with
      | some r => insertOne p c r h
      | none =>
        if (h.nd c).ty ∉ childTypes (h.nd p).ty then (.error (cannot h c p), h) else
        bnd (leave c h) fun _ h => bnd (appendChild n p c h) fun _ h => (.ok c, h)

/-- `Node.replaceChild` for a node that is no fragment (:139-164); the result None is `none`. -/
def replaceOne (p c o : Nat) (h : H) : R (Option Nat) :=
  if (h.nd c).ty ∉ childTypes (h.nd p).ty then (.error (cannot h c p), h) else
  if c = o then (.ok none, h) else
  bnd (leave c h) fun _ h =>
  if o ∉ (h.nd p).kids then (.error notFound, h) else
  let h := h.sKids p ((h.nd p).kids.set ((h.nd p).kids.idxOf o) c)
  let h := (h.sParent c (some p)).sParent o none
  let h := clearIf (withKids (h.nd c).ty || withKids (h.nd o).ty) p h
  let h := h.sNext c (h.nd o).next
  let h := h.sPrev c (h.nd o).prev
  let h := (h.sNext o none).sPrev o none
  let h := h.oNext (h.nd c).prev (some c)
  let h := h.oPrev (h.nd c).next (some c)
  (.ok (some o), h)

/-- `p.replaceChild(c, o)`: `Node.replaceChild` (:134-164), `Childless.replaceChild` (:1001-1003), `Entity.replaceChild` (:1418-1420) -/
def replaceChild (n p c o : Nat) (h : H) : R (Option Nat) :=
  if childless (h.nd p).ty then (.error (noKids h p "HierarchyRequestErr" " nodes do not have children"), h)
  else if (h.nd p).ty = 6 then (.error (err "HierarchyRequestErr" "cannot replace children of an entity node"), h)
  else if (h.nd c).ty = 11 then
    let ref := (h.nd o).next
    bnd (removeChild p o h) fun _ h => bnd (insertBefore n p c ref h) fun x h => (.ok (some x), h)
  else replaceOne p c o h

end PyLean.TextLibs.Dom
