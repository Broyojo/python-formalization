import PyLean.TextLibs.Et.Elem

/-! What iselement, the methods of the Python class Element, SubElement, Comment, ProcessingInstruction and the methods of QName do: every step in its order, with its arguments, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (failF className ClassName)
open PyLean.TextLibs.Op (fmt over Over RaiseF)
open PyLean.CoreLibs.Cli (Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- True if the object has an attribute `tag`, whatever it is, else False; an exception of the look that is no AttributeError goes out. -/
def IsElementIs (x : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after b := W.test "hasattr(_, 'tag')" [x]; gives (W.bool b)
theorem isElement_only : Only (fun a s R => IsElementIs W a s (Ret R) (Err R)) (isElement W) := by same_e IsElementIs isElement []

/-! ### Element -/

/-- An `attrib` (the one empty dict of the def if it is left out) that is neither a dict nor a frozendict is refused with a TypeError that names its class, before anything is set. Else `tag` is set, then `attrib` to a new dict with the items of `attrib` and after them those of the keywords, then `_children` to a new empty list.
`text` and `tail` are not set: they are the None of the class. The tag is not looked at. -/
def ElemInitIs (a : O × O × Option O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag, attrib, extra) := a
  let attrib := attrib.getD (W.glob "{}")
  after b := W.test "isinstance(_, (dict, frozendict))" [attrib];
  if b = false then (ClassName W h attrib s fun c s => after t := W.text c; raises "TypeError" (cs "attrib must be dict or frozendict, not " ++ t)) else
  then! W.setattr "tag" self tag; after d := W.call "{**_, **_}" [attrib, extra]; then! W.setattr "attrib" self d; after l := W.call "[]" []; then! W.setattr "_children" self l; gives ()
theorem elemInit_only : Only (fun a s R => ElemInitIs W a s (Ret R) (Err R)) (elemInit W) := by same_e ElemInitIs elemInit []
/-- `<`, the text of the name of the class, a space, the repr of the tag, ` at 0x`, the id in small hexadecimal digits, `>`. The class, the tag and the id are asked for before the first text is made. -/
def ElemReprIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ClassName W h self s fun c s => get_ t := "tag" self; after i := W.num "id(_)" [self]; after c := W.text c; after t := W.repr t;
  gives (W.str (cs "<" ++ c ++ cs " " ++ t ++ cs " at " ++ altHex i ++ cs ">"))
theorem elemRepr_only : Only (fun a s R => ElemReprIs W a s (Ret R) (Err R)) (elemRepr W) := by same_e ElemReprIs elemRepr []
/-- The class of the element is called with the tag and the attributes, as they are, and what it gives is the result. -/
def MakeElementIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, tag, attrib) := a; get_ c := "__class__" self; Go h (W.call "_(_, _)" [c, tag, attrib]) s k
theorem makeElement_only : Only (fun a s R => MakeElementIs W a s (Ret R) (Err R)) (makeElement W) := by same_e MakeElementIs makeElement []
/-- `makeelement` of the element is called with its tag and its attributes; the new element gets the same text, then the same tail, then by a slice assignment all children of the element, and is the result. -/
def ElemCopyIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  get_ t := "tag" self; get_ a := "attrib" self; after e := W.call "_.makeelement(_, _)" [self, t, a];
  get_ x := "text" self; then! W.setattr "text" e x; get_ x := "tail" self; then! W.setattr "tail" e x; then! W.call "_[:] = _" [e, self]; gives e
theorem elemCopy_only : Only (fun a s R => ElemCopyIs W a s (Ret R) (Err R)) (elemCopy W) := by same_e ElemCopyIs elemCopy []
/-- The length of `_children` -/
def ElemLenIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ l := "_children" self; after n := W.num "len(_)" [l]; gives (W.int n)
theorem elemLen_only : Only (fun a s R => ElemLenIs W a s (Ret R) (Err R)) (elemLen W) := by same_e ElemLenIs elemLen []
/-- A DeprecationWarning with this text is given for the caller's line (`stacklevel=2`); if that raises, as with `-W error`, the exception goes out. Then: True if there is a child, else False. -/
def ElemBoolIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "warnings.warn(_, _, stacklevel=_)" [W.s "Testing an element's truth value will always return True in future versions.  Use specific 'len(elem)' or 'elem is not None' test instead.", W.glob "DeprecationWarning", W.int 2];
  get_ l := "_children" self; after n := W.num "len(_)" [l]; gives (W.bool (n != 0))
theorem elemBool_only : Only (fun a s R => ElemBoolIs W a s (Ret R) (Err R)) (elemBool W) := by same_e ElemBoolIs elemBool []
/-- What `_children` gives for the index, an int or a slice or anything else, with its exceptions -/
def ElemGetItemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ l := "_children" a.1; Idx W h l a.2 s k
theorem elemGetItem_only : Only (fun a s R => ElemGetItemIs W a s (Ret R) (Err R)) (elemGetItem W) := by same_e ElemGetItemIs elemGetItem []
/-- For a slice each item of the value is checked by `_assert_is_element`, in order, in one walk; for any other index the value itself is. Only then the value is stored in `_children` at the index: a value that can be walked once only is empty by then. The first exception goes out, and nothing is stored. -/
def ElemSetItemIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, index, element) := a
  let store (s : U) : Prop := get_ l := "_children" self; then! W.call "_[_] = _" [l, index, element]; gives ()
  ift (W.test "isinstance(_, slice)" [index]) then Over W h n element () (fun _ x s k => then! W.call "_._assert_is_element(_)" [self, x]; gives ()) s (fun _ s => store s)
  else (then! W.call "_._assert_is_element(_)" [self, element]; store s)
theorem elemSetItem_only (n : Nat) : Only (fun a s R => ElemSetItemIs W n a s (Ret R) (Err R)) (elemSetItem W n) := by same_e ElemSetItemIs elemSetItem []
/-- The index, or the slice, is deleted from `_children`. -/
def ElemDelItemIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := get_ l := "_children" a.1; then! W.call "del _[_]" [l, a.2]; gives ()
theorem elemDelItem_only : Only (fun a s R => ElemDelItemIs W a s (Ret R) (Err R)) (elemDelItem W) := by same_e ElemDelItemIs elemDelItem []
/-- The new child is checked by `_assert_is_element` and then appended to `_children`. -/
def ElemAppendIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_._assert_is_element(_)" [a.1, a.2]; get_ l := "_children" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()
theorem elemAppend_only : Only (fun a s R => ElemAppendIs W a s (Ret R) (Err R)) (elemAppend W) := by same_e ElemAppendIs elemAppend []
/-- Each item is checked and appended before the next one is asked for: the items before a bad one stay, and an item can depend on what was appended. `_children` is read anew for each. -/
def ElemExtendIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Over W h n a.2 () (fun _ x s k => ElemAppendIs W (a.1, x) s k h) s k
theorem elemExtend_only (n : Nat) : Only (fun a s R => ElemExtendIs W n a s (Ret R) (Err R)) (elemExtend W n) := by same_e ElemExtendIs elemExtend [ElemAppendIs, elemAppend]
/-- The new child is checked, before the index is looked at, and then `_children.insert` is called with the index and the child. -/
def ElemInsertIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, index, x) := a; then! W.call "_._assert_is_element(_)" [self, x]; get_ l := "_children" self; then! W.call "_.insert(_, _)" [l, index, x]; gives ()
theorem elemInsert_only : Only (fun a s R => ElemInsertIs W a s (Ret R) (Err R)) (elemInsert W) := by same_e ElemInsertIs elemInsert []
/-- Nothing happens for an instance of the Python class Element or a subclass; for anything else, an element of the C class too, a TypeError with the name of its type. The element itself is not used. -/
def AssertElemIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after b := W.test "isinstance(_, _Element_Py)" [a.2]; if b = false then NotElem W h a.2 s else gives ()
theorem assertElem_only : Only (fun a s R => AssertElemIs W a s (Ret R) (Err R)) (assertElem W) := by same_e AssertElemIs assertElem []
/-- `_children.remove` is called with the object. After a ValueError of it, and no other exception: a TypeError with the name of the type for a class or for an object that iselement refuses, else a ValueError `<repr of the object> not in <repr of the element>`; both hide the first exception. -/
def ElemRemoveIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, x) := a
  let bad (s : U) : Prop := TypeName W h x s fun n s => after m := W.call "_ % _" [W.s "expected an Element, not %s", n]; RaiseNone W h (W.exc "TypeError" [m]) s
  let missing (s : U) : Prop :=
    after b := W.test "isinstance(_, type)" [x]; if b = true then bad s else after b := W.test "iselement(_)" [x]; if b = false then bad s else
    after p := W.repr x; after q := W.repr self; RaiseNone W h (W.exc "ValueError" [W.str (p ++ cs " not in " ++ q)]) s
  let g := Exc W "ValueError" (fun _ s => missing s) h
  Go g (W.attr "_children" self) s fun l s => Go g (W.call "_.remove(_)" [l, x]) s fun _ s => gives ()
theorem elemRemove_only : Only (fun a s R => ElemRemoveIs W a s (Ret R) (Err R)) (elemRemove W) := by same_e ElemRemoveIs elemRemove []
/-- The function of ElementPath with this name is called with the element, the path and the namespaces, None if they are left out; its result is the result. -/
def ElemPathIs (name : String) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, path, ns) := a; Go h (W.call name [self, path, ns.getD W.none]) s k
theorem elemPath_only (name : String) : Only (fun a s R => ElemPathIs W name a s (Ret R) (Err R)) (elemPath W name) := by same_e ElemPathIs elemPath []
theorem elemFind_only : Only (fun a s R => ElemPathIs W "ElementPath.find(_, _, _)" a s (Ret R) (Err R)) (elemFind W) := elemPath_only W _
theorem elemFindall_only : Only (fun a s R => ElemPathIs W "ElementPath.findall(_, _, _)" a s (Ret R) (Err R)) (elemFindall W) := elemPath_only W _
theorem elemIterfind_only : Only (fun a s R => ElemPathIs W "ElementPath.iterfind(_, _, _)" a s (Ret R) (Err R)) (elemIterfind W) := elemPath_only W _
/-- ElementPath.findtext is called with the element, the path, the default and the namespaces, each None if it is left out; its result is the result. -/
def ElemFindtextIs (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, path, dflt, ns) := a; Go h (W.call "ElementPath.findtext(_, _, _, _)" [self, path, dflt.getD W.none, ns.getD W.none]) s k
theorem elemFindtext_only : Only (fun a s R => ElemFindtextIs W a s (Ret R) (Err R)) (elemFindtext W) := by same_e ElemFindtextIs elemFindtext []
/-- The attribute dict is emptied, the same dict and not a new one; `_children` becomes a new empty list; then `text` and then `tail` become None. The tag stays. -/
def ElemClearIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ d := "attrib" self; then! W.call "_.clear()" [d]; after l := W.call "[]" []; then! W.setattr "_children" self l; then! W.setattr "text" self W.none; then! W.setattr "tail" self W.none; gives ()
theorem elemClear_only : Only (fun a s R => ElemClearIs W a s (Ret R) (Err R)) (elemClear W) := by same_e ElemClearIs elemClear []
/-- What `attrib.get` gives for the key and the default, None if that is left out -/
def ElemGetIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, key, dflt) := a; get_ d := "attrib" self; Go h (W.call "_.get(_, _)" [d, key, dflt.getD W.none]) s k
theorem elemGet_only : Only (fun a s R => ElemGetIs W a s (Ret R) (Err R)) (elemGet W) := by same_e ElemGetIs elemGet []
/-- The value is stored in `attrib` under the key; neither is checked. -/
def ElemSetIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, key, v) := a; get_ d := "attrib" self; then! W.call "_[_] = _" [d, key, v]; gives ()
theorem elemSet_only : Only (fun a s R => ElemSetIs W a s (Ret R) (Err R)) (elemSet W) := by same_e ElemSetIs elemSet []
/-- `attrib.keys()` and `attrib.items()`: the views of the dict itself -/
def ElemViewIs (name : String) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ d := "attrib" self; Go h (W.call name [d]) s k
theorem elemKeys_only : Only (fun a s R => ElemViewIs W "_.keys()" a s (Ret R) (Err R)) (elemKeys W) := by same_e ElemViewIs elemKeys []
theorem elemItems_only : Only (fun a s R => ElemViewIs W "_.items()" a s (Ret R) (Err R)) (elemItems W) := by same_e ElemViewIs elemItems []
/-- A tag that is equal to `*` counts as None. The element itself is yielded first, if the tag is None or the element's tag is equal to it (the element's tag on the left). Then, for each child in `_children`, which is read after that yield, everything of `iter` of the child with the same tag is yielded before the next child is
asked for. -/
def ElemIterIs (n : Nat) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag) := a
  let tag := tag.getD W.none
  after star := W.test "_ == _" [tag, W.s "*"];
  let tag := if star = true then W.none else tag
  let rest (s : U) : Prop := get_ l := "_children" self; Over W h n l () (fun _ e s k => after g := W.call "_.iter(_)" [e, tag]; then! W.call "yield from _" [g]; gives ()) s k
  if W.isNone tag = true then (then! W.call "yield" [self]; rest s) else
  get_ t := "tag" self; after b := W.test "_ == _" [t, tag]; if b = true then (then! W.call "yield" [self]; rest s) else rest s
theorem elemIter_only (n : Nat) : Only (fun a s R => ElemIterIs W n a s (Ret R) (Err R)) (elemIter W n) := by same_e ElemIterIs elemIter []
/-- `t` is yielded if it is true. -/
abbrev YieldTrue (h : O → U → Prop) (t : O) (s : U) (k : U → Prop) : Prop := Go h (W.truth t) s fun b s => if b = true then Go h (W.call "yield" [t]) s fun _ s => k s else k s
/-- Nothing for an element whose tag is neither a str nor None, as a comment or a processing instruction. Else the text is yielded, if it is true; then for each item that the element gives when it is walked: everything of its `itertext`, then its tail, if that is true. The element's own tail is not yielded. -/
def ElemItertextIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ tag := "tag" self; after b := W.test "isinstance(_, str)" [tag];
  let run (s : U) : Prop := get_ t := "text" self; YieldTrue W h t s fun s =>
    Over W h n self () (fun _ e s k => after g := W.call "_.itertext()" [e]; then! W.call "yield from _" [g]; get_ t := "tail" e; YieldTrue W h t s fun s => gives ()) s k
  if b = true then run s else if W.isNone tag = true then run s else gives ()
theorem elemItertext_only (n : Nat) : Only (fun a s R => ElemItertextIs W n a s (Ret R) (Err R)) (elemItertext W n) := by
  intro a s R; rw [run_iff]
  unfold ElemItertextIs elemItertext yieldTrue; push_e [YieldTrue]
  refine tries_congr (fun t s => tries_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases b <;> cases W.isNone t <;> rfl

/-! ### The functions that make elements -/

/-- A new dict with the items of `attrib` (the one empty dict of the def if it is left out) and then those of the keywords; `makeelement` of the parent with the tag and this dict; what it gives is appended to the parent by its `append`, and is the result. -/
def SubElementIs (a : O × O × Option O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (parent, tag, attrib, extra) := a
  after d := W.call "{**_, **_}" [attrib.getD (W.glob "{}"), extra]; after e := W.call "_.makeelement(_, _)" [parent, tag, d]; then! W.call "_.append(_)" [parent, e]; gives e
theorem subElement_only : Only (fun a s R => SubElementIs W a s (Ret R) (Err R)) (subElement W) := by same_e SubElementIs subElement []
/-- A new Element whose tag is the function Comment itself, with the text, None if it is left out -/
def CommentIs (text : Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after e := W.call "Element(_)" [W.glob "Comment"]; then! W.setattr "text" e (text.getD W.none); gives e
theorem comment_only : Only (fun a s R => CommentIs W a s (Ret R) (Err R)) (comment W) := by same_e CommentIs comment []
/-- A new Element whose tag is the function ProcessingInstruction itself. Its text is the target, and for a true `text` then what is now its text, plus a space, plus `text`. -/
def ProcInstIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a.2.getD W.none
  after e := W.call "Element(_)" [W.glob "ProcessingInstruction"]; then! W.setattr "text" e a.1;
  if? text then (get_ t := "text" e; Add W h t (W.s " ") s fun t s => Add W h t text s fun t s => then! W.setattr "text" e t; gives e) else gives e
theorem procInst_only : Only (fun a s R => ProcInstIs W a s (Ret R) (Err R)) (procInst W) := by same_e ProcInstIs procInst []

/-! ### QName -/

/-- With a true `tag` the attribute `text` becomes `{<text of the first>}<text of the tag>`; else the first argument itself, unchecked. -/
def QnameInitIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, uri, tag) := a
  let tag := tag.getD W.none
  let store (x : O) (s : U) : Prop := then! W.setattr "text" self x; gives ()
  if? tag then (after p := W.text uri; after q := W.text tag; store (W.str (cs "{" ++ p ++ cs "}" ++ q)) s) else store uri s
theorem qnameInit_only : Only (fun a s R => QnameInitIs W a s (Ret R) (Err R)) (qnameInit W) := by same_e QnameInitIs qnameInit []
/-- The attribute `text`, a str or not -/
def QnameStrIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "text" self) s k
theorem qnameStr_only : Only (fun a s R => QnameStrIs W a s (Ret R) (Err R)) (qnameStr W) := by same_e QnameStrIs qnameStr []
/-- `<`, the name of the class, a space, the repr of `text`, `>` -/
def QnameReprIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ClassName W h self s fun c s => after c := W.text c; get_ t := "text" self; after t := W.repr t; gives (W.str (cs "<" ++ c ++ cs " " ++ t ++ cs ">"))
theorem qnameRepr_only : Only (fun a s R => QnameReprIs W a s (Ret R) (Err R)) (qnameRepr W) := by same_e QnameReprIs qnameRepr []
/-- The hash of `text`, so that of the str that the QName is equal to -/
def QnameHashIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ t := "text" self; Go h (W.call "hash(_)" [t]) s k
theorem qnameHash_only : Only (fun a s R => QnameHashIs W a s (Ret R) (Err R)) (qnameHash W) := by same_e QnameHashIs qnameHash []
/-- What the comparison `op` gives for the two texts if the other is a QName, else for the text and the other object itself; any object, not made a bool -/
def QnameCmpIs (op : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, other) := a
  ift (W.test "isinstance(_, QName)" [other]) then (get_ x := "text" self; get_ y := "text" other; Go h (W.call op [x, y]) s k) else (get_ x := "text" self; Go h (W.call op [x, other]) s k)
theorem qnameCmp_only (op : String) : Only (fun a s R => QnameCmpIs W op a s (Ret R) (Err R)) (qnameCmp W op) := by same_e QnameCmpIs qnameCmp []
end
end PyLean.TextLibs.Et
