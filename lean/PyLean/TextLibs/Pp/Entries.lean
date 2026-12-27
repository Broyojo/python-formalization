import PyLean.Registry
import PyLean.TextLibs.Pp.Laws

/-! Registry entries of Lib/pprint.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry

namespace Pp
def SafeKeyBody : Prop := ∀ (U O : Type) (W : World U O), Only (SafeLtSteps W) (fun x => safeLt W x.1 x.2) ∧ Only (SafeTupleSteps W) (safeTuple W)
theorem safeKeyBody_proven : SafeKeyBody := fun _ _ W => ⟨safeLt_only W, safeTuple_only W⟩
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
end Pp

def ppScope : String := "TextLibs/Pp/Model.lean, Spec.lean. An object is a value of any type, and every operation on one, and every other method of self, is any function of the state: it can raise any exception, change the printer and everything else, and answer differently the next time. Only says that the body fulfils the statement and that no function with another outcome does; an exception of a step goes out with the state that the step left. Limits: indent, width and _pending_prefix_len of a printer are ints, and _compact, _expand, _readable and _recursive bools, as the bodies store them; the numbers indent, allowance and level that a method is given are ints; the globals id, type, len, str, bool and int are the builtins, and id() runs nothing; reading the attribute write of a stream runs nothing; the parameters are given (defaults are not stated); RecursionError and MemoryError. Difftest difftest/textlibs_pprint.py: scripted objects and methods that log, raise and change the printer. "

def ppEntries : List Entry := [
  { id := "pprint-safe-key", pyFile := "Lib/pprint.py", pyFns := ["_safe_key.__init__", "_safe_key.__lt__", "_safe_tuple"]
    statement := "_safe_key(a) < _safe_key(b) is the object that a < b gives, whatever it is; if a < b raises TypeError, it is whether (str(type(a)), id(a)) comes before (str(type(b)), id(b)), the two texts being made in this order; any other exception goes out. _safe_tuple(t) is the pair of _safe_key(t[0]) and _safe_key(t[1])."
    source := "Lib/pprint.py:98-99, 101-106, 109-111", status := .proven
    prop := ``Pp.SafeKeyBody, thm := some ``Pp.safeKeyBody_proven
    notes := ppScope ++ "A _safe_key is taken for the object in its slot obj, which is all that __init__ stores and all that is read of it; other is a _safe_key, as in every use." },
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
    notes := ppScope ++ "The five tests for a dataclass (:212-216) are steps in their order, each asked only if those before it hold; the import of is_dataclass succeeds. What the table holds is not in this entry, nor what the printers do." },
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
    notes := ppScope ++ "PrettyPrinter and pprint are globals, any code; the methods of what PrettyPrinter gives too. A keyword of pp that pprint does not have, or has twice, is refused by the call, which is any code here." },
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
    notes := "bugs/textlibs-pprint-bytes-allowance.yaml: 24 times b'a', width 15, allowance 1." }
]

end PyLean.TextLibs
