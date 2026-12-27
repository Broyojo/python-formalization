import PyLean.TextLibs.Et.Tape

/-! Functions that one could write in place of those of Lib/xml/etree/ElementTree.py, each with one mistake of meaning, and ways to make more of them. They are refuted in Et/Wrong*.lean. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now nowIs onAll failF className)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

/-- The test `n` is asked, and its answer taken for yes -/
def sure (n : String) (W : World St V) : World St V := { W with test := fun m a => do let b ← W.test m a; return b || m == n }
/-- Every truth is asked, and its answer taken for yes -/
def allTrue (W : World St V) : World St V := { W with truth := fun o => do let _ ← W.truth o; return true }

section
variable {U O : Type} (W : World U O)

/-- `makeelement` that makes an Element, whatever the class of `self` -/
def makePlain : O × O × O → M U O O := fun (_, tag, attrib) => W.call "Element(_, _)" [tag, attrib]
/-- `extend` that looks at all elements before it adds the first -/
def extendLate (n : Nat) : O × O → M U O Unit := fun (self, l) => do
  over W n l () fun _ x => do_ W "_._assert_is_element(_)" [self, x]
  over W n l () fun _ x => do do_ W "_.append(_)" [← W.attr "_children" self, x]
/-- `iter` that leaves out the element itself -/
def iterBelow (n : Nat) : O × Option O → M U O Unit := fun (self, tag) => do
  let tag := tag.getD W.none
  let tag := if (← isText W tag "*") = true then W.none else tag
  over W n (← W.attr "_children" self) () fun _ e => do yieldFrom W (← W.call "_.iter(_)" [e, tag])
/-- `itertext` that goes on with the tail of the element itself -/
def itertextTail (n : Nat) : O → M U O Unit := fun self => do
  elemItertext W n self
  yieldTrue W (← W.attr "tail" self)
/-- `__eq__` that says no to all that is not a QName -/
def eqStrict : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, QName)" [other]) = true then
    let a ← W.attr "text" self
    W.call "_ == _" [a, ← W.attr "text" other]
  else return W.bool false
/-- `__init__` that takes any object as the root -/
def treeInitAny : O × Option O × Option O → M U O Unit := fun (self, element, file) => do
  W.setattr "_root" self (element.getD W.none)
  if (← W.truth (file.getD W.none)) = true then do_ W "_.parse(_)" [self, file.getD W.none]
/-- `_serialize_text` that leaves out the tail -/
def textOnly (n : Nat) : O × O → M U O Unit := fun (write, elem) => do
  over W n (← W.call "_.itertext()" [elem]) () fun _ part => writeTo W write part
/-- `parse` that gives the root, not the tree -/
def parseRoot : O × Option O → M U O O := fun (source, parser) => do
  let tree ← W.call "ElementTree()" []
  W.call "_.parse(_, _)" [tree, source, parser.getD W.none]
/-- `close` that does not look for open elements -/
def closeLax : O → M U O O := fun self => W.attr "_root" self
/-- `_start` that gives the names of the attributes as expat has them, `uri}name` -/
def startRaw : O × O × O → M U O O := fun (self, tag, l) => do
  let fix ← W.attr "_fixname" self
  let tag ← W.call "_(_)" [fix, tag]
  let d ← W.call "{}" []
  if (← W.truth l) = true then
    let n ← W.num "len(_)" [l]
    let _ ← eachX (fun (_ : Unit) (i : Nat) => do
      let v ← idx W l (W.int (2 * (i : Int) + 1))
      do_ W "_[_] = _" [d, ← idx W l (W.int (2 * (i : Int))), v]) (List.range ((n.toNat + 1) / 2)) ()
  W.call "_.start(_, _)" [← W.attr "target" self, tag, d]
/-- `_end` that gives the tag as expat has it -/
def endRaw : O × O → M U O O := fun (self, tag) => do W.call "_.end(_)" [← W.attr "target" self, tag]
/-- `feed` that says that this is all -/
def feedFinal : O × O → M U O Unit := fun (self, data) => expatErrors W self do do_ W "_.Parse(_, _)" [← W.attr "parser" self, data, W.bool true]
/-- The handler of `end` that reports the tag, not the element -/
def reportTag : O × O × O × O → M U O Unit := fun (tag, event, append, _) => report W append event tag
/-- `_iter_namespaces` from the first list to the last, so from the outermost element -/
def nsForward (n : Nat) : O × O × Option O → M U O Unit := fun (_, stack, _) => over W n stack () fun _ l => do if (← W.truth l) = true then yieldFrom W l
end
end PyLean.TextLibs.Et
