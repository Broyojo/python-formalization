import PyLean.Registry
import PyLean.TextLibs.Pp.Laws
import PyLean.TextLibs.Pp.StrP
import PyLean.TextLibs.Pp.SafeRepr
import PyLean.TextLibs.Pp.Room
import PyLean.TextLibs.Pp.EvalRead
import PyLean.TextLibs.Pp.Wrong

/-! Registry entries of Lib/pprint.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry

namespace Pp
def SafeKeyBody : Prop := ∀ (U O : Type) (W : World U O), KeySlots W ∧ Only (SafeLtSteps W) (fun x => safeLt W x.1 x.2) ∧ Only (SafeTupleSteps W) (safeTuple W)
theorem safeKeyBody_proven : SafeKeyBody := fun _ _ W => ⟨keySlots W, safeLt_only W, safeTuple_only W⟩
def ModuleCalls : Prop := ∀ (U O : Type) (W : World U O) (F : Front U O),
  PprintSpec W F (pprintCall W F) ∧ PformatSpec W F (pformatCall W F) ∧ PpSpec W F (ppCall W F) ∧ InitSpec W (initCall W) ∧ PpPrintLaw W F
theorem moduleCalls_proven : ModuleCalls := fun _ _ W F => ⟨(callLaw W F).1, (callLaw W F).2.1, (callLaw W F).2.2.1, (callLaw W F).2.2.2, ppPrintLaw W F⟩
def RecursionBody : Prop := ∀ (U O : Type) (W : World U O), Only (RecursionSteps W) (recursion W)
theorem recursionBody_proven : RecursionBody := fun _ _ W => recursion_only W
def InitBody : Prop := ∀ (U O : Type) (W : World U O), Only (InitSteps W) (initB W)
theorem initBody_proven : InitBody := fun _ _ W => init_only W
def FrontBody : Prop := ∀ (U O : Type) (W : World U O) (S : Meths U O), Only (PprintSteps W S) (pprintB W S) ∧ Only (PformatSteps W S) (pformatB W S) ∧
  Only (IsrecursiveSteps W S) (isrecursiveB W S) ∧ Only (IsreadableSteps W S) (isreadableB W S)
theorem frontBody_proven : FrontBody := fun _ _ W S => ⟨pprint_only W S, pformat_only W S, isrecursive_only W S, isreadable_only W S⟩
def ReprBody : Prop := ∀ (U O : Type) (W : World U O) (S : Meths U O), Only (ReprSteps W S) (fun a => reprB W S a.1 a.2.1 a.2.2) ∧
  Only (FormatSteps S) (fun a => formatB S a.1 a.2.1 a.2.2.1 a.2.2.2)
theorem reprBody_proven : ReprBody := fun _ _ W S => ⟨repr_only W S, format_only S⟩
def FormatBody : Prop := ∀ (U O : Type) (W : World U O) (S : Meths U O), Only (Format_Steps W S) (fun a => formatMB W S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
theorem formatBody_proven : FormatBody := fun _ _ W S => format__only W S
def BlockBody : Prop := ∀ (U O : Type) (W : World U O) (S : Meths U O),
  Only (BlockSteps true) (fun a => blockStart (U := U) (O := O) a.1 a.2) ∧ Only (BlockSteps false) (fun a => blockEnd (U := U) (O := O) a.1 a.2) ∧
  Only ChildIndentSteps (fun a => childIndent (U := U) (O := O) a.1 a.2) ∧ Only (PaddingSteps W) (writePadding W) ∧
  Only (FormatChildSteps S) (fun a => formatChild S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2)
theorem blockBody_proven : BlockBody := fun _ _ W S => ⟨blockStart_only, blockEnd_only, childIndent_only, padding_only W, formatChild_only S⟩
def UserBody : Prop := ∀ (U O : Type) (W : World U O) (S : Meths U O), Only (UserSteps W S) (fun a => userB W S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
theorem userBody_proven : UserBody := fun _ _ W S => user_only W S
def ModuleBody : Prop := ∀ (U O : Type) (W : World U O) (F : Front U O), Only (PprintFSteps F) (fun x => pprintF F x.1 x.2) ∧ Only (PformatFSteps W F) (fun x => pformatF W F x.1 x.2) ∧
  Only (PpSteps F) (fun x => ppF F x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ Only (TripleSteps W F (·.1)) (safereprF W F) ∧ Only (TripleSteps W F (·.2.1)) (isreadableF W F) ∧
  Only (TripleSteps W F (·.2.2)) (isrecursiveF W F)
theorem moduleBody_proven : ModuleBody := fun _ _ W F => ⟨pprintF_only F, pformatF_only W F, pp_only F, saferepr_only W F, isreadableF_only W F, isrecursiveF_only W F⟩
def MappingBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O), Only (DictSteps W S) (fun x => dictP W S x.1 x.2) ∧
  Only (FrozendictSteps W S) (fun x => frozendictP W S x.1 x.2) ∧ Only (OrderedSteps W S) (fun x => orderedP W S x.1 x.2) ∧ Only (ProxySteps W S) (fun x => proxyP W S x.1 x.2) ∧
  Only (DefaultSteps W S) (fun x => defaultP W S x.1 x.2) ∧ Only (CounterSteps W S) (fun x => counterP W S x.1 x.2)
theorem mappingBody_proven : MappingBody := fun _ _ W S => ⟨dictP_only W S, frozendictP_only W S, orderedP_only W S, proxyP_only W S, defaultP_only W S, counterP_only W S⟩
def ViewBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O), Only (ViewSteps W S) (fun x => viewP W S x.1 x.2) ∧ Only (AbcViewSteps W S) (fun x => abcViewP W S x.1 x.2)
theorem viewBody_proven : ViewBody := fun _ _ W S => ⟨viewP_only W S, abcViewP_only W S⟩
def SequenceBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O), Only (ListSteps W S) (fun x => listP W S x.1 x.2) ∧ Only (TupleSteps W S) (fun x => tupleP W S x.1 x.2) ∧
  Only (SetSteps W S) (fun x => setP' W S x.1 x.2) ∧ Only (DequeSteps W S) (fun x => dequeP W S x.1 x.2)
theorem sequenceBody_proven : SequenceBody := fun _ _ W S => ⟨listP_only W S, tupleP_only W S, setP_only W S, dequeP_only W S⟩
def FieldsBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O), Only (DataclassSteps W S) (fun x => dataclassP W S x.1 x.2) ∧
  Only (NamespaceSteps W S) (fun x => namespaceP W S x.1 x.2) ∧ Only (TemplateSteps W S) (fun x => templateP W S x.1 x.2) ∧
  Only (InterpolationSteps W S) (fun x => interpolationP W S x.1 x.2)
theorem fieldsBody_proven : FieldsBody := fun _ _ W S => ⟨dataclassP_only W S, namespaceP_only W S, templateP_only W S, interpolationP_only W S⟩
def BytesBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O), (∀ fuel, Only (BytesSteps W S fuel) (fun x => bytesP W S fuel x.1 x.2)) ∧
  Only (BytearraySteps W S) (fun x => bytearrayP W S x.1 x.2)
theorem bytesBody_proven : BytesBody := fun _ _ W S => ⟨bytesP_only W S, bytearrayP_only W S⟩
def ItemsBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O) (fuel : Nat), Only (DictItemsSteps W S fuel) (fun x => dictItemsP W S fuel x.1 x.2) ∧
  Only (NsItemsSteps W S fuel) (fun x => nsItemsP W S fuel x.1 x.2) ∧ Only (FormatItemsSteps W S fuel) (fun x => formatItemsP W S fuel x.1 x.2) ∧
  Only (ChainSteps W S fuel) (fun x => chainP W S fuel x.1 x.2)
theorem itemsBody_proven : ItemsBody := fun _ _ W S n => ⟨dictItemsP_only W S n, nsItemsP_only W S n, formatItemsP_only W S n, chainP_only W S n⟩
def StrBody : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O) (rep : T → T), Only (StrSteps W S rep) (fun x => strP W S rep x.1 x.2)
theorem strBody_proven : StrBody := fun _ _ W S rep => strP_only W S rep
def SafeReprBody : Prop := ∀ (U O : Type) (W : World3 U O) (S : O → O → O → Int → M U O (O × O × O)) (fuel : Nat),
  Only (SafeReprSteps W S fuel) (fun x => safeReprB W S fuel x.1 x.2.1 x.2.2.1 x.2.2.2)
theorem safeReprBody_proven : SafeReprBody := fun _ _ W S fuel => safeRepr_only W S fuel
end Pp

def ppScope : String := "TextLibs/Pp/Model.lean, Spec.lean. An object is a value of any type, and every operation on one, and every other method of self, is any function of the state: it can raise any exception, change the printer and everything else, and answer differently the next time. Only says that the body fulfils the statement and that no function with another outcome does; an exception of a step goes out with the state that the step left. Limits: indent, width and _pending_prefix_len of a printer are ints, and _compact, _expand, _readable and _recursive bools, as the bodies store them; the numbers indent, allowance and level that a method is given are ints; the globals id, type, len, str, bool and int are the builtins, and id() runs nothing; reading the attribute write of a stream runs nothing; the parameters are given (how a call is bound to them, and the defaults, are in pprint-calls); RecursionError and MemoryError. Difftest difftest/textlibs_pprint.py: scripted objects and methods that log, raise and change the printer. "

/-- For the entries of the printers. -/
def ppPrinterScope : String := ppScope ++ "Printers.lean, PrintersSpec.lean. The other printers and helpers that a body calls on self are among those methods; what they do is in their own entries, and the entries together are not composed. The type of an object is read as o.__class__, which runs nothing, and its __name__ each time it is used; the globals sorted, list, bytes, repr, id and types are the builtins; reading a method of an object is not a step of its own. "

def ppEntries : List Entry := [
  { id := "pprint-safe-key", pyFile := "Lib/pprint.py", pyFns := ["_safe_key.__init__", "_safe_key.__lt__", "_safe_tuple"]
    statement := "_safe_key.__init__(k, obj), for any key k and any object: obj is then in the slot k.obj, whatever was there, the slot of every other key is as before, nothing else changes or is called, and it returns None. _safe_key(a) < _safe_key(b), of two keys whose slots are filled, is the object that a < b gives, whatever it is; if a < b raises TypeError, it is whether (str(type(a)), id(a)) comes before (str(type(b)), id(b)), the two texts being made in this order; any other exception goes out. _safe_tuple(t) is the pair of two new keys, made by __init__, the first with t[0] in its slot and the second with t[1]; t[0] is asked first; an exception goes out."
    source := "Lib/pprint.py:98-99, 101-106, 109-111", status := .proven
    prop := ``Pp.SafeKeyBody, thm := some ``Pp.safeKeyBody_proven
    notes := ppScope ++ "Call.lean (keyInit, keyLt, keyTuple, KeySlots). The slots of all keys are a part of the state that the operations on objects do not touch; the statement says that __lt__ and _safe_tuple over the slots are safeLt and safeTuple over the objects in them, and what these do. other is a _safe_key with its slot filled, as in every use. Wrong.lean refutes an __init__ that stores nothing, that fills the slot of another key, and that fills every slot. Difftest pp.key, pp.keytuple." },
  { id := "pprint-unorderable-order", pyFile := "Lib/pprint.py", pyFns := ["_safe_key.__lt__"]
    statement := "Among objects of which no two can be compared (a < b raises TypeError) and that are alive together, so that no two have the same id: no _safe_key is less than itself, the order is transitive, and of two different objects one is less than the other. So sorting them has one result."
    source := "docstring at Lib/pprint.py:87-94", status := .proven
    prop := ``Pp.UnorderableOrder, thm := some ``Pp.unorderableOrder_proven
    notes := "Pp/Laws.lean. str(type(a)) gives a text that does not change. With objects that can be compared among them it is false: pprint-key-transitive. Wrong functions that it refutes: comparing the names only (two objects of one type), <= in place of <, always False." },
  { id := "pprint-key-transitive", pyFile := "Lib/pprint.py", pyFns := ["_safe_key.__lt__"]
    statement := "Among ints, floats and the empty frozenset the order of _safe_key is transitive, so that what is printed of a dict with sort_dicts does not depend on the order in which its keys were inserted."
    source := "Doc/library/pprint.rst:82-84", status := .refuted
    prop := ``Pp.KeyTransitive, thm := some ``Pp.keyTransitive_refuted
    bug := some "textlibs-pprint-sort-cycle"
    notes := "The property in Lean is the first half, of the order. Floats are whole numbers. bugs/textlibs-pprint-sort-cycle.yaml: 5.0 < frozenset() < 1, and not 5.0 < 1." },
  { id := "pprint-recursion", pyFile := "Lib/pprint.py", pyFns := ["_recursion"]
    statement := "_recursion(o) is '<Recursion on ' + type(o).__name__ + ' with id=' + the decimal digits of id(o) + '>'."
    source := "Lib/pprint.py:952-954", status := .proven
    prop := ``Pp.RecursionBody, thm := some ``Pp.recursionBody_proven
    notes := ppScope ++ "__name__ is a text, also if a metaclass gives it." },
  { id := "pprint-init", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter.__init__"]
    statement := "PrettyPrinter.__init__: int(indent), then int(width); ValueError('indent must be >= 0') if the first is negative; ValueError('depth must be > 0') if depth is not None and depth <= 0; ValueError('width must be != 0') if width is 0; ValueError('compact and expand are incompatible') if both are true, expand being asked only if compact is. The first that holds is raised, and nothing is stored. Else _depth, _indent_per_level, _width, _stream (sys.stdout, read then, if stream is None), bool(compact), bool(expand), _sort_dicts and _underscore_numbers are stored, the last two as they are given."
    source := "Lib/pprint.py:115-170", status := .proven
    prop := ``Pp.InitBody, thm := some ``Pp.initBody_proven
    notes := ppScope },
  { id := "pprint-front", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter.pprint", "PrettyPrinter.pformat", "PrettyPrinter.isrecursive", "PrettyPrinter.isreadable"]
    statement := "pprint(o): nothing if self._stream is None; else self._format(o, self._stream, 0, 0, {}, 0), and then '\\n' is written to what self._stream is by then. pformat(o): the same into a new StringIO, without the newline, and its getvalue(). isrecursive(o): the third of self.format(o, {}, 0, 0). isreadable(o): the second if it is false, else whether the third is false."
    source := "Lib/pprint.py:172-175, 177-180, 182-183, 185-187", status := .proven
    prop := ``Pp.FrontBody, thm := some ``Pp.frontBody_proven
    notes := ppScope ++ "isreadable need not give a bool: for an object whose repr is '' it gives ''." },
  { id := "pprint-format-method", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._format"]
    statement := "_format(o, stream, indent, allowance, context, level): _pending_prefix_len is taken and set to 0. If id(o) is in context, _recursion(o) is written, _recursive becomes True and _readable False. Else rep = self._repr(o, context, level); if len(rep) > _width - indent - the prefix - allowance: the printer that _dispatch has for type(o).__repr__, if there is one, runs with context[id(o)] set and level + 1, and the key is deleted afterwards; if there is none and o is an instance of a dataclass with repr=True whose __repr__ is the generated one, _pprint_dataclass runs in the same way. In all other cases rep is written. If the printer raises, the key stays."
    source := "Lib/pprint.py:189-223", status := .proven
    prop := ``Pp.FormatBody, thm := some ``Pp.formatBody_proven
    notes := ppScope ++ "The five tests for a dataclass (:213-218) are steps in their order, each asked only if those before it hold; the import of is_dataclass succeeds. What the table holds is not in this entry, nor what the printers do." },
  { id := "pprint-repr-format", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._repr", "PrettyPrinter.format"]
    statement := "_repr(o, context, level) is the first of self.format(o, context.copy(), self._depth, level); _readable becomes False if the second is false, and _recursive True if the third is true. format(o, context, maxlevels, level) is self._safe_repr with the same arguments."
    source := "Lib/pprint.py:649-656, 658-663", status := .proven
    prop := ``Pp.ReprBody, thm := some ``Pp.reprBody_proven
    notes := ppScope ++ "format, _safe_repr give a triple." },
  { id := "pprint-blocks", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._format_block_start", "PrettyPrinter._format_block_end", "PrettyPrinter._child_indent", "PrettyPrinter._write_indent_padding", "PrettyPrinter._format_child"]
    statement := "With _expand: _format_block_start(t, indent) is t, a newline and indent spaces, _format_block_end(t, indent) a newline, indent spaces and t, _child_indent(indent, n) is indent, and _write_indent_padding(write) writes _indent_per_level spaces. Without: t, t, indent + n, and _indent_per_level - 1 spaces. No spaces are no call of write, and a negative number of spaces is none. _format_child(..., n) sets _pending_prefix_len to n if _expand, runs self._format with the other arguments, and sets it to 0 at the end, also after an exception, which goes out."
    source := "Lib/pprint.py:225-228, 230-233, 235-238, 256-261, 245-254", status := .proven
    prop := ``Pp.BlockBody, thm := some ``Pp.blockBody_proven
    notes := ppScope },
  { id := "pprint-user", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_user_dict", "PrettyPrinter._pprint_user_list", "PrettyPrinter._pprint_user_string"]
    statement := "_pprint_user_dict, _pprint_user_list and _pprint_user_string(o, stream, indent, allowance, context, level) are self._format(o.data, stream, indent, allowance, context, level - 1)."
    source := "Lib/pprint.py:748-749, 753-754, 758-759", status := .proven
    prop := ``Pp.UserBody, thm := some ``Pp.userBody_proven
    notes := ppScope ++ "The three bodies are the same text, and one function of the model; the difftest runs each." },
  { id := "pprint-functions", pyFile := "Lib/pprint.py", pyFns := ["pprint", "pformat", "pp", "saferepr", "isreadable", "isrecursive"]
    statement := "pprint(o, stream, indent, width, depth, compact, expand, sort_dicts, underscore_numbers) makes PrettyPrinter with these and calls its pprint(o); pformat the same without a stream, and gives its pformat(o). pp(o, *args, sort_dicts, **kwargs) is pprint(o, *args, sort_dicts=sort_dicts, **kwargs). saferepr(o), isreadable(o) and isrecursive(o) are the first, second and third of PrettyPrinter()._safe_repr(o, {}, None, 0), where PrettyPrinter() has indent 1, width 80, no depth, no stream, compact and expand False, sort_dicts True and underscore_numbers False."
    source := "Lib/pprint.py:46-54, 57-63, 66-68, 71-73, 76-78, 81-83, 115-117", status := .proven
    prop := ``Pp.ModuleBody, thm := some ``Pp.moduleBody_proven
    notes := ppScope ++ "PrettyPrinter and pprint are globals, any code; the methods of what PrettyPrinter gives too. A keyword of pp that pprint does not have, or has twice, is refused by the call, which is any code here. The defaults are in pprint-calls." },
  { id := "pprint-calls", pyFile := "Lib/pprint.py", pyFns := ["pprint", "pformat", "pp", "PrettyPrinter.__init__"]
    statement := "For every list of arguments by position and all keywords: the signatures are pprint(object, stream=None, indent=1, width=80, depth=None, *, compact=False, expand=False, sort_dicts=True, underscore_numbers=False), pformat the same without stream, PrettyPrinter(indent=1, width=80, depth=None, stream=None, *, and the same four), pp(object, *args, sort_dicts=False, **kwargs). A parameter is the argument at its place, else the keyword of its name, else the default; the body then runs with these. TypeError, and nothing runs, if a keyword is unknown (not for pp) or names a parameter that an argument by position has, if there are too many arguments by position (not for pp), or if object is missing. pp calls pprint with object, args, sort_dicts, which is False if it is not given, and the other keywords. So pp(o) makes PrettyPrinter with the same arguments as pprint(o) but for sort_dicts, which is False and not True."
    source := "Lib/pprint.py:46-48, 57-59, 66-68, 115-117", status := .proven
    prop := ``Pp.ModuleCalls, thm := some ``Pp.moduleCalls_proven
    notes := ppScope ++ "Call.lean. bindCall is the binding of a call written as a loop over the keywords; what a body does with the parameters is in pprint-functions and pprint-init. The keywords of a call are all different. Limits: the text of the TypeError is not stated; self of __init__ is given by position. Wrong.lean refutes, for pp: the default True, *args dropped, sort_dicts dropped; for pprint: width 79, sort_dicts False, depth 1; for pformat: width 79, sort_dicts False, indent 2. Difftest pp.c.pprint, pp.c.pformat, pp.c.pp, pp.c.init." },
  { id := "pprint-wrap-bytes", pyFile := "Lib/pprint.py", pyFns := ["_wrap_bytes_repr"]
    statement := "_wrap_bytes_repr(b, width, allowance), for all bytes b, every width and every allowance >= 0, gives the reprs of pieces that are not empty and together are b. Each piece has at most 4 bytes, or its repr at most width characters. Each but the last is a multiple of 4 bytes long, and the repr of it and the next 4 bytes would have more than width - allowance characters. If len(b) is no multiple of 4, the last has at most 4 bytes or its repr at most width - allowance characters."
    source := "Lib/pprint.py:957-972; Doc/library/pprint.rst:55-57", status := .proven
    prop := ``Pp.WrapLaw, thm := some ``Pp.wrapLaw_proven
    notes := "Pp/Model.lean (wrapBytes, the loop), Laws.lean. It holds for any function in the place of repr; the difftest (pp.wrap) uses that of bytes. allowance is a number of brackets, never negative. b is exactly a bytes object. Wrong functions that it refutes: one piece for all, 4 bytes in each piece whatever the width, a last piece that is left out, no allowance for the last piece." },
  { id := "pprint-wrap-bytes-last", pyFile := "Lib/pprint.py", pyFns := ["_wrap_bytes_repr"]
    statement := "The last piece of _wrap_bytes_repr(b, width, allowance) has at most 4 bytes or a repr of at most width - allowance characters, also if len(b) is a multiple of 4."
    source := "Lib/pprint.py:963-964; Doc/library/pprint.rst:55-57", status := .refuted
    prop := ``Pp.LastFits, thm := some ``Pp.lastFits_refuted
    bug := some "textlibs-pprint-bytes-allowance"
    notes := "bugs/textlibs-pprint-bytes-allowance.yaml: 24 times b'a', width 15, allowance 1." },
  { id := "pprint-mappings", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_dict", "PrettyPrinter._pprint_frozendict", "PrettyPrinter._pprint_ordered_dict", "PrettyPrinter._pprint_mappingproxy", "PrettyPrinter._pprint_default_dict", "PrettyPrinter._pprint_counter"]
    statement := "What each printer writes and calls, in order. dict: '{' as _format_block_start gives it, the padding, _format_dict_items with allowance + 1 unless it is empty, and '}' as _format_block_end gives it; the items are sorted by _safe_tuple if _sort_dicts is true. frozendict and Counter: repr(o) if empty; else the same between Name({ and }) with allowance + 2, at the indent that _child_indent(indent, len(Name) + 1) gives, for a Counter with most_common(). OrderedDict: repr(o) if empty; else Name(, the list of its items by _format_child with allowance + 1 and prefix len(Name) + 1, and ). mappingproxy: the same with a copy() and prefix 13, also if it is empty. defaultdict: repr(o) if empty; else Name(, the _repr of default_factory, a comma, and _pprint_dict with allowance + 1 in the same line if _expand, else in the next one at indent + len(Name) + 1, and )."
    source := "Lib/pprint.py:279-291, 295-317, 321-336, 521-532, 665-678, 682-698", status := .proven
    prop := ``Pp.MappingBody, thm := some ``Pp.mappingBody_proven
    notes := ppPrinterScope },
  { id := "pprint-views", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_dict_view", "PrettyPrinter._pprint_mapping_abc_view"]
    statement := "A view of a dict: Name([ and ]) as the block methods give them, and between them, unless len is 0, _format_items with allowance + 2 of the view, or if _sort_dicts is true of the list sorted by _safe_tuple for dict_items and by _safe_key for the others. A view of collections.abc: Name(, self._format of its _mapping with the same arguments, and )."
    source := "Lib/pprint.py:340-360, 362-368", status := .proven
    prop := ``Pp.ViewBody, thm := some ``Pp.viewBody_proven
    notes := ppPrinterScope },
  { id := "pprint-sequences", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_list", "PrettyPrinter._pprint_tuple", "PrettyPrinter._pprint_set", "PrettyPrinter._pprint_deque"]
    statement := "list and tuple: the opening bracket, _format_items with the allowance and the length of the closing text, and the closing text, which is ,) for a tuple of one without _expand. set, frozenset and subclasses: repr(o) if empty; else the items sorted by _safe_key between { and } if the class is set, else between Name({ and }), then at indent + len(Name) + 1 unless _expand. deque: repr(o) if empty; else Name([ and the items at the same indent; without a maxlen allowance + 2 and ]); with one allowance 2, and the _repr of maxlen in a new line, behind the ] if _expand."
    source := "Lib/pprint.py:385-389, 393-401, 405-421, 725-744", status := .proven
    prop := ``Pp.SequenceBody, thm := some ``Pp.sequenceBody_proven
    notes := ppPrinterScope },
  { id := "pprint-fields", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_dataclass", "PrettyPrinter._pprint_simplenamespace", "PrettyPrinter._pprint_template", "PrettyPrinter._pprint_interpolation"]
    statement := "Name(, _format_namespace_items of the pairs of a name and a value at a new indent with the same allowance, and ). The new indent is indent + _indent_per_level if _expand, else indent + len(Name) + 1; the block methods write the start with it and the end with it less _indent_per_level. The pairs are the fields with repr=True of a dataclass; o.__dict__.items() of a namespace, whose Name is namespace if its type is SimpleNamespace and that of the class if not; strings and interpolations of a Template; value, expression, conversion and format_spec of an Interpolation, but without _expand these four stand without names, by _format_items at indent + len(Name)."
    source := "Lib/pprint.py:263-275, 536-551, 763-780, 782-811", status := .proven
    prop := ``Pp.FieldsBody, thm := some ``Pp.fieldsBody_proven
    notes := ppPrinterScope ++ "The list of a dataclass's fields and their values is one step; the import of fields succeeds." },
  { id := "pprint-bytes", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_bytes", "PrettyPrinter._pprint_bytearray"]
    statement := "_pprint_bytes: repr(o) if there are at most 4 bytes. Else the pieces of _wrap_bytes_repr(o, _width - indent, allowance), each but the first behind a newline and indent spaces; at level 1 in parentheses as the block methods give them, and first indent grows by _indent_per_level if _expand and by 1 if not, and allowance by 1. _pprint_bytearray: bytearray(, then _pprint_bytes(bytes(o)) with allowance + 1 and level + 1, at indent + 10, or if _expand behind _indent_per_level spaces at indent + _indent_per_level, and )."
    source := "Lib/pprint.py:483-503, 507-517", status := .proven
    prop := ``Pp.BytesBody, thm := some ``Pp.bytesBody_proven
    notes := ppPrinterScope ++ "The generator _wrap_bytes_repr is an iterator that is asked for each piece when the one before is written; its pieces are in pprint-wrap-bytes. The loop ends in a mark if it runs longer than any number of passes given." },
  { id := "pprint-items", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._format_dict_items", "PrettyPrinter._format_namespace_items", "PrettyPrinter._format_items", "PrettyPrinter._pprint_chain_map"]
    statement := "_format_dict_items: for each item the _repr of the key, ': ' and the value by _format_child, at the indent _child_indent gives for len + 2; the last one with the allowance, the others with 1. _format_namespace_items: key=, and the value in the same way for len + 1, or ... if its id is in context. Behind each but the last a comma, a newline and the indent; behind the last a comma if _expand. _format_items: the padding, then each item: if _compact, its _repr goes into this line if with two characters more it fits the room left, else into a new line if it fits a whole one; the room is less by the allowance for the last item; in all other cases _format prints it in its own line, with the allowance if it is the last and with 1 if not, and a comma follows the last if _expand. _pprint_chain_map: repr(o) if there are no maps; else Name(, each map by _format in its own line, the last with allowance + 1, and the closing )."
    source := "Lib/pprint.py:555-578, 580-605, 607-647, 702-721", status := .proven
    prop := ``Pp.ItemsBody, thm := some ``Pp.itemsBody_proven
    notes := ppPrinterScope ++ "The last item of a dict, a namespace and a ChainMap is that with the number len - 1, whatever the iterator gives; len(object.maps) is asked again at each map. A loop ends in a mark if it runs longer than any number of passes given. The items of _format_items are read one ahead, before the item is printed." },
  { id := "pprint-str-body", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_str"]
    statement := "_pprint_str of a str: its repr if it is empty or is not cut; else the reprs of the pieces, each but the first behind a newline and indent spaces. At level 1 they stand in parentheses as the block methods give them, and first indent grows by _indent_per_level if _expand and by 1 if not, and allowance by 1. The pieces are, line by line as splitlines(True) gives them, the line if its repr has at most _width - indent characters, else runs of its words (each \\S*\\s*) that are as long as fit there; the last word of the last line counts allowance more."
    source := "Lib/pprint.py:426-479", status := .proven
    prop := ``Pp.StrBody, thm := some ``Pp.strBody_proven
    notes := ppPrinterScope ++ "StrP.lean. The object is exactly a str; repr of a str is any function of the text, that of str in the difftest (pp.str); splitlines and re.findall are written out for this pattern, with the white space of UnicodeObj, and import re succeeds." },
  { id := "pprint-str-pieces", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_str"]
    statement := "The pieces into which _pprint_str cuts a str, for every text, width and allowance >= 0: none is empty and together they are the text, so that the literals that are printed give it back; each is one word with the white space behind it, or its repr fits the width, and for the last also with the allowance; and they are not cut without need: where two meet there is white space, and either a line ends there or the repr of the piece with the next word is longer than width - allowance."
    source := "Doc/library/pprint.rst:55-57; Lib/pprint.py:432-468", status := .proven
    prop := ``Pp.StrLaw, thm := some ``Pp.strLaw_proven
    notes := "StrP.lean. The pieces are those of pprint-str-body, for any function in the place of repr. width is _width - indent, allowance a number of brackets, never negative. The allowance counts in the last word, also where the cut is made before it. Wrong functions that it refutes: the whole text as one piece, each word a piece of its own, a last piece without regard to the allowance, a cut in a word, a line that is left out." },
  { id := "pprint-room", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_dict", "PrettyPrinter._pprint_frozendict", "PrettyPrinter._pprint_ordered_dict", "PrettyPrinter._pprint_dict_view", "PrettyPrinter._pprint_list", "PrettyPrinter._pprint_tuple", "PrettyPrinter._pprint_set", "PrettyPrinter._pprint_mappingproxy", "PrettyPrinter._pprint_default_dict", "PrettyPrinter._pprint_counter", "PrettyPrinter._pprint_deque"]
    statement := "Without _expand, for objects that are not empty: if the methods that print what is enclosed end in a line that leaves the allowance they are given free of _width, then each of these printers, which writes its closing brackets behind it, ends in a line that leaves its own allowance free."
    source := "Doc/library/pprint.rst:55-57", status := .proven
    prop := ``Pp.RoomLaw, thm := some ``Pp.roomLaw_proven
    notes := "Room.lean. For any world and any measure of the current line that write moves by the length of a text; the closing texts have no newline. What is assumed of the methods is not proven of them: where an item cannot be broken they leave no room. A deque only without maxlen, which writes its last line whatever its length. Empty objects are written as they are. Wrong functions that it refutes: the same allowance passed on, allowance + 1 for a tuple of one or for a set of another class, a closing text of one character more." },
  { id := "pprint-room-fields", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._pprint_simplenamespace", "PrettyPrinter._pprint_dataclass", "PrettyPrinter._pprint_template", "PrettyPrinter._pprint_interpolation", "PrettyPrinter._pprint_mapping_abc_view"]
    statement := "The same for a SimpleNamespace, a dataclass, a Template, an Interpolation and a view of collections.abc."
    source := "Doc/library/pprint.rst:55-57", status := .refuted
    prop := ``Pp.RoomFields, thm := some ``Pp.roomFields_refuted
    bug := some "textlibs-pprint-fields-allowance"
    notes := "Room.lean. The property in Lean says that it holds for one of the five at least, so that its refutation is one for each. bugs/textlibs-pprint-fields-allowance.yaml: SimpleNamespace(a=[1, 1, 1, 1]) with width 24 is a line of 25." },
  { id := "pprint-eval", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter.pformat", "PrettyPrinter._format", "PrettyPrinter._repr", "PrettyPrinter._safe_repr", "PrettyPrinter._pprint_dict", "PrettyPrinter._pprint_list", "PrettyPrinter._pprint_tuple", "PrettyPrinter._pprint_str", "PrettyPrinter._format_items", "PrettyPrinter._format_dict_items", "PrettyPrinter._format_child"]
    statement := "eval(pformat(x)) == x, for every x built of None, True, False, ints, strs, lists, tuples and dicts, and every PrettyPrinter without a depth, whatever its indent, width, compact, expand and sort_dicts: pformat ends, and an evaluator of Python expressions that is written without regard to pprint gives for its text a value with the same types and contents as x, in which each dict has the same keys with the same values, maybe in another order."
    source := "Doc/library/pprint.rst:11-12", status := .proven
    prop := ``Pp.PformatLaw, thm := some ``Pp.pformatLaw_proven
    notes := "Eval.lean: the values, repr of an atom, the evaluator evalText, a function from texts to values, and Same. EvalLit.lean: a literal of a str or an int is read back. EvalRead.lean: the law. Round.lean: the bodies of the other entries (pprint-front, -format-method, -repr-format, -blocks, -mappings, -sequences, -items, -str-body, -safe-repr) call each other, with the table of printers, over a heap with the text written so far and the iterators, and the text is in the grammar Reads. The evaluator knows white space, which may have newlines only within brackets, None, True, False, ints in decimal with a minus, string literals with their escapes and next to each other, parentheses, tuples, lists and dict displays with their last comma, in which a later equal key (1 == True) replaces the value; it refuses what else Python has. What x is: code points up to 0x10FFFF, keys of dicts hashable and pairwise not equal, as in every Python value; ints of at most 4300 digits, as repr and eval refuse longer ones; at most 199 lists, tuples and dicts in each other, since the tokenizer refuses more than 200 open brackets. repr of a str is the model of unicode_repr, that of an int its decimal digits. Limits: floats, complex, bytes, sets, Ellipsis, the classes of collections, subclasses and underscore_numbers are not among the values; that Python's parser can run out of stack below 200 brackets (MemoryError) is out of scope, as is RecursionError. sorted gives any order of the same items. compact and expand are not both true, as __init__ ensures. No value is in itself. The difftest runs pformat and the evaluator on values (pp.plain) with the real pformat and eval, and the evaluator against eval on texts in and near the grammar (pp.eval): where it gives a value, eval gives the same. Wrong.lean refutes printers that write nothing, (1) for (1,), a str without its last piece, and a list without its last item." },
  { id := "pprint-safe-repr", pyFile := "Lib/pprint.py", pyFns := ["PrettyPrinter._safe_repr"]
    statement := "_safe_repr(o, context, maxlevels, level) gives (text, readable, recursive). str, bytes, bytearray, float, complex, bool and None: repr(o), True, False. int: the same, or with _underscore_numbers the digits in groups. Empty dict, frozendict, list, tuple: {}, Name(), [], (), True, False. Else, if maxlevels is true and level >= maxlevels, the brackets with ... between them, False, and whether id(o) is in context; if it is in context, _recursion(o), False, True. Else id(o) is put into context, self.format(x, context, maxlevels, level + 1) gives the text of each item, for a dict of each key and value, sorted by _safe_tuple if _sort_dicts is true, and id(o) is taken out; readable is whether all are, recursive whether one is. A view that has a _mapping: Name( and the format of it at the same level ); one whose class only has it: repr(o); another view: Name([ and its items, sorted if _sort_dicts, ]). Any other object: repr(o), whether it is not empty and does not start with '<', and False. If a step raises within the items, id(o) stays in context."
    source := "Lib/pprint.py:818-945", status := .proven
    prop := ``Pp.SafeReprBody, thm := some ``Pp.safeReprBody_proven
    notes := ppPrinterScope ++ "SafeRepr.lean. readable is the object that the and of the answers gives, not always a bool; the statement in Lean says which. The kind of o is a function of o that gives the first test which holds: type(o), issubclass and typ.__repr__ run no code (a metaclass that changes them is out of scope). For a class that is a subclass of two of these the order of the tests is the kind's. ', '.join and '%s' of the texts are steps, which can raise if format is overridden. A loop ends in a mark if it runs longer than any number of passes given." }
]

end PyLean.TextLibs
