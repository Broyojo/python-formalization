# Review of 48 rows: 46 of Modules/_elementtree.c (line < 2170), 2 of Modules/_pickle.c
48 FAITHFUL, 0 HOLLOW. All 15 older HOLLOW rows and both pickle rows are mended. By reading, and one script of some 45 small calls on 3.15.2, all as the laws say.

## English to correct
- etc-copies: "RuntimeError 'reentrant call inside Element.__repr__'" is wrong. Seen on 3.15.2: 'reentrant call inside xml.etree.ElementTree.Element.__repr__', for a subclass S 'reentrant call inside S.__repr__'. The proposition (nameOfType of the type) and Diff.lean are right. Write: "with the tp_name of its type, xml.etree.ElementTree.Element for Element itself".
- etc-search and etc-search-wrong, source: create_elementiter is at :2362-2387, not :2352-2375.

## Sentences to add
- etc-copies: "The function that copies the parts is an argument `dc` of the law of __deepcopy__; in C it is the helper deepcopy of this entry, whose own argument `whole` is __deepcopy__." Better: state it once for deepcopyAll, which no statement names now.
- etc-copies: "The function that reads the keys is an argument of the law of __setstate__; in C it is element_setstate_from_Python."
- etc-copies: "A repr with a lone surrogate is outside of the model." It stands only in the docstring of IO.repr.
- etc-copies: say in the statement, not only in the notes, that more than 4 children after an earlier copied child is the case without a claim, unless the array was already out of the block.
- etc-subs: "A step 0 is ValueError 'slice step cannot be zero', raised by the unpacking of the slice; it is an exception of that call in the law."
- etc-make: "After an exception the element is as it was" holds only for what __init__ itself does; a call that it makes may have changed the element.
- etc-make: for SubElement the statement also fixes the texts of wrong counts and wrong types ('... argument 1 must be xml.etree.ElementTree.Element, not int'); the English leaves the texts out.

## Limits that are written and judged to leave out no common case
- 4 to 5 children during a deep copy: written in the notes of etc-copies and in `test`.
- 2**59 children; checks of clinic; __del__ of dropped objects; one thread.
- The backward slice with step 1: stated as it is, with the bug id.

## Test
- __deepcopy__: of the memo only its length is compared. The key id(self) and the value rest on reading.
- No type name longer than 200 bytes in the generator, so the cut of raise_type_error rests on reading.

## Leads (known, not developed)
- Growth during a deep copy and the backward slice touch memory wrongly in C; set() works on a borrowed dict.

## Not checked line by line
- Proofs. Registration and `proven` come from Entries.lean, TextLibs.lean and registry.tsv; a grep for sorry, native_decide, axioms in EtC found nothing. No build was run.
- MakeWrong.lean and MethodsWrong.lean: first lines of the definitions read (longer bodies not), a few refutations only; Pickle ReadWrong/Wrong: only those of the two rows.
- Diff.lean from line 330 on (parsing of cases, dispatch), except the lines for init, copy, deepcopy, setstate, repr.
- PySlice_AdjustIndices (`adjustIndices`, module RangeSlice) is used in the slice laws and was taken as reviewed there.
- pickle: SkipConsumed and ReadIntoFromFile are arguments of ReadIntoLaw; their own laws belong to other rows.

## Patterns
- Laws write the whole heap after the call, so "nothing else changes" is always included.
- The remaining weakness is a callee as an argument (dc, whole, fromPython): right in each law, the tie is only in the mirror.
