import PyLean.TextLibs.Et.Base

/-! Lib/xml/etree/ElementTree.py:121-513, CPython 3.15.2: iselement, the Python class Element, SubElement, Comment, ProcessingInstruction and QName. See Et/Base.lean for the words. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (failF className)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX cs)

/-- `%#x` of an int -/
def hexT : Nat → Nat → T
  | 0, _ => []
  | k + 1, n => (if n < 16 then [] else hexT k (n / 16)) ++ [if n % 16 < 10 then 48 + n % 16 else 87 + n % 16]
def altHex (i : Int) : T := (if i < 0 then cs "-" else []) ++ cs "0x" ++ hexT (i.natAbs + 1) i.natAbs

section
variable {U O : Type} (W : World U O)

/-- Lib/xml/etree/ElementTree.py:121-123 -/
def isElement : O → M U O O := fun x => do return W.bool (← W.test "hasattr(_, 'tag')" [x])

/-! ### Element -/

/-- Lib/xml/etree/ElementTree.py:167-173; `extra` is the dict of the keywords. -/
def elemInit : O × O × Option O × O → M U O Unit := fun (self, tag, attrib, extra) => do
  let attrib := attrib.getD (W.glob "{}")
  if (← W.test "isinstance(_, (dict, frozendict))" [attrib]) = false then
    fail W "TypeError" (cs "attrib must be dict or frozendict, not " ++ (← W.text (← className W attrib)))
  else
  W.setattr "tag" self tag
  W.setattr "attrib" self (← W.call "{**_, **_}" [attrib, extra])
  W.setattr "_children" self (← W.call "[]" [])
/-- Lib/xml/etree/ElementTree.py:175-176 -/
def elemRepr : O → M U O O := fun self => do
  let c ← className W self
  let t ← W.attr "tag" self
  let i ← W.num "id(_)" [self]
  let c ← W.text c
  let t ← W.repr t
  return W.str (cs "<" ++ c ++ cs " " ++ t ++ cs " at " ++ altHex i ++ cs ">")
/-- Lib/xml/etree/ElementTree.py:178-187 -/
def makeElement : O × O × O → M U O O := fun (self, tag, attrib) => do W.call "_(_, _)" [← W.attr "__class__" self, tag, attrib]
/-- Lib/xml/etree/ElementTree.py:189-194 -/
def elemCopy : O → M U O O := fun self => do
  let t ← W.attr "tag" self
  let elem ← W.call "_.makeelement(_, _)" [self, t, ← W.attr "attrib" self]
  W.setattr "text" elem (← W.attr "text" self)
  W.setattr "tail" elem (← W.attr "tail" self)
  do_ W "_[:] = _" [elem, self]
  return elem
/-- Lib/xml/etree/ElementTree.py:196-197 -/
def elemLen : O → M U O O := fun self => do return W.int (← W.num "len(_)" [← W.attr "_children" self])
/-- Lib/xml/etree/ElementTree.py:199-206 -/
def elemBool : O → M U O O := fun self => do
  do_ W "warnings.warn(_, _, stacklevel=_)" [W.s "Testing an element's truth value will always return True in future versions.  Use specific 'len(elem)' or 'elem is not None' test instead.", W.glob "DeprecationWarning", W.int 2]
  return W.bool ((← W.num "len(_)" [← W.attr "_children" self]) != 0)
/-- Lib/xml/etree/ElementTree.py:208-209 -/
def elemGetItem : O × O → M U O O := fun (self, index) => do idx W (← W.attr "_children" self) index
/-- Lib/xml/etree/ElementTree.py:211-217 -/
def elemSetItem (n : Nat) : O × O × O → M U O Unit := fun (self, index, element) => do
  if (← W.test "isinstance(_, slice)" [index]) = true then over W n element () fun _ elt => do_ W "_._assert_is_element(_)" [self, elt]
  else do_ W "_._assert_is_element(_)" [self, element]
  do_ W "_[_] = _" [← W.attr "_children" self, index, element]
/-- Lib/xml/etree/ElementTree.py:219-220 -/
def elemDelItem : O × O → M U O Unit := fun (self, index) => do do_ W "del _[_]" [← W.attr "_children" self, index]
/-- Lib/xml/etree/ElementTree.py:222-231 -/
def elemAppend : O × O → M U O Unit := fun (self, x) => do
  do_ W "_._assert_is_element(_)" [self, x]
  do_ W "_.append(_)" [← W.attr "_children" self, x]
/-- Lib/xml/etree/ElementTree.py:233-241 -/
def elemExtend (n : Nat) : O × O → M U O Unit := fun (self, elements) => over W n elements () fun _ x => elemAppend W (self, x)
/-- Lib/xml/etree/ElementTree.py:243-246 -/
def elemInsert : O × O × O → M U O Unit := fun (self, index, x) => do
  do_ W "_._assert_is_element(_)" [self, x]
  do_ W "_.insert(_, _)" [← W.attr "_children" self, index, x]
/-- Lib/xml/etree/ElementTree.py:248-252 -/
def assertElem : O × O → M U O Unit := fun (_, e) => do
  if (← W.test "isinstance(_, _Element_Py)" [e]) = false then notElem W e
/-- Lib/xml/etree/ElementTree.py:254-274 -/
def elemRemove : O × O → M U O Unit := fun (self, x) =>
  tryX (do do_ W "_.remove(_)" [← W.attr "_children" self, x]) (on W "ValueError" fun _ => do
    let bad : M U O Unit := do
      let m ← fmt W "expected an Element, not %s" (← typeName W x)
      raiseNone W (W.exc "TypeError" [m])
    if (← W.test "isinstance(_, type)" [x]) = true then bad
    else if (← W.test "iselement(_)" [x]) = false then bad
    else do
      let a ← W.repr x
      let b ← W.repr self
      raiseNone W (W.exc "ValueError" [W.str (a ++ cs " not in " ++ b)]))
/-- `ElementPath.<name>(self, path, namespaces)`: Lib/xml/etree/ElementTree.py:276-286, 303-313, 315-325 -/
def elemPath (name : String) : O × O × Option O → M U O O := fun (self, path, ns) => W.call name [self, path, ns.getD W.none]
def elemFind : O × O × Option O → M U O O := elemPath W "ElementPath.find(_, _, _)"
def elemFindall : O × O × Option O → M U O O := elemPath W "ElementPath.findall(_, _, _)"
def elemIterfind : O × O × Option O → M U O O := elemPath W "ElementPath.iterfind(_, _, _)"
/-- Lib/xml/etree/ElementTree.py:288-301 -/
def elemFindtext : O × O × Option O × Option O → M U O O := fun (self, path, dflt, ns) => W.call "ElementPath.findtext(_, _, _, _)" [self, path, dflt.getD W.none, ns.getD W.none]
/-- Lib/xml/etree/ElementTree.py:327-336 -/
def elemClear : O → M U O Unit := fun self => do
  do_ W "_.clear()" [← W.attr "attrib" self]
  W.setattr "_children" self (← W.call "[]" [])
  W.setattr "text" self W.none
  W.setattr "tail" self W.none
/-- Lib/xml/etree/ElementTree.py:338-349 -/
def elemGet : O × O × Option O → M U O O := fun (self, key, dflt) => do W.call "_.get(_, _)" [← W.attr "attrib" self, key, dflt.getD W.none]
/-- Lib/xml/etree/ElementTree.py:351-359 -/
def elemSet : O × O × O → M U O Unit := fun (self, key, v) => do do_ W "_[_] = _" [← W.attr "attrib" self, key, v]
/-- Lib/xml/etree/ElementTree.py:361-367 and 369-375 -/
def elemKeys : O → M U O O := fun self => do W.call "_.keys()" [← W.attr "attrib" self]
def elemItems : O → M U O O := fun self => do W.call "_.items()" [← W.attr "attrib" self]
/-- Lib/xml/etree/ElementTree.py:377-397 -/
def elemIter (n : Nat) : O × Option O → M U O Unit := fun (self, tag) => do
  let tag := tag.getD W.none
  let tag := if (← isText W tag "*") = true then W.none else tag
  if W.isNone tag = true then yield_ W self
  else if (← W.test "_ == _" [← W.attr "tag" self, tag]) = true then yield_ W self
  over W n (← W.attr "_children" self) () fun _ e => do yieldFrom W (← W.call "_.iter(_)" [e, tag])
/-- `if t: yield t` -/
def yieldTrue (t : O) : M U O Unit := do if (← W.truth t) = true then yield_ W t
/-- Lib/xml/etree/ElementTree.py:399-416 -/
def elemItertext (n : Nat) : O → M U O Unit := fun self => do
  let tag ← W.attr "tag" self
  let stop ← if (← W.test "isinstance(_, str)" [tag]) = true then pure false else pure !(W.isNone tag)
  if stop = true then pure () else
  yieldTrue W (← W.attr "text" self)
  over W n self () fun _ e => do
    yieldFrom W (← W.call "_.itertext()" [e])
    yieldTrue W (← W.attr "tail" e)

/-! ### The functions that make elements -/

/-- Lib/xml/etree/ElementTree.py:419-434 -/
def subElement : O × O × Option O × O → M U O O := fun (parent, tag, attrib, extra) => do
  let attrib ← W.call "{**_, **_}" [attrib.getD (W.glob "{}"), extra]
  let element ← W.call "_.makeelement(_, _)" [parent, tag, attrib]
  do_ W "_.append(_)" [parent, element]
  return element
/-- Lib/xml/etree/ElementTree.py:437-448 -/
def comment : Option O → M U O O := fun text => do
  let element ← W.call "Element(_)" [W.glob "Comment"]
  W.setattr "text" element (text.getD W.none)
  return element
/-- Lib/xml/etree/ElementTree.py:451-465 -/
def procInst : O × Option O → M U O O := fun (target, text) => do
  let text := text.getD W.none
  let element ← W.call "Element(_)" [W.glob "ProcessingInstruction"]
  W.setattr "text" element target
  if (← W.truth text) = true then
    W.setattr "text" element (← add W (← add W (← W.attr "text" element) (W.s " ")) text)
  return element

/-! ### QName -/

/-- Lib/xml/etree/ElementTree.py:484-487 -/
def qnameInit : O × O × Option O → M U O Unit := fun (self, uri, tag) => do
  let tag := tag.getD W.none
  let x ← if (← W.truth tag) = true then do
      let a ← W.text uri
      let b ← W.text tag
      pure (W.str (cs "{" ++ a ++ cs "}" ++ b))
    else pure uri
  W.setattr "text" self x
/-- Lib/xml/etree/ElementTree.py:488-489 -/
def qnameStr : O → M U O O := fun self => W.attr "text" self
/-- Lib/xml/etree/ElementTree.py:490-491 -/
def qnameRepr : O → M U O O := fun self => do
  let a ← W.text (← className W self)
  let b ← W.repr (← W.attr "text" self)
  return W.str (cs "<" ++ a ++ cs " " ++ b ++ cs ">")
/-- Lib/xml/etree/ElementTree.py:492-493 -/
def qnameHash : O → M U O O := fun self => do W.call "hash(_)" [← W.attr "text" self]
/-- `self.text <op> other.text` for a QName, else `self.text <op> other`: Lib/xml/etree/ElementTree.py:494-497, 498-501, 502-505, 506-509, 510-513 -/
def qnameCmp (op : String) : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, QName)" [other]) = true then
    let a ← W.attr "text" self
    W.call op [a, ← W.attr "text" other]
  else W.call op [← W.attr "text" self, other]
end
end PyLean.TextLibs.Et
