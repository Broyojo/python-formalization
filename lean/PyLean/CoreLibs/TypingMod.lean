import PyLean.Registry
import PyLean.CoreLibs.TypingMod.Law6

/-! Lib/typing.py, CPython 3.15.2: what is stated and proven about it. The models are in TypingMod/, the difftests difftest/corelibs_typing_diff.py and corelibs_typing2_diff.py (with corelibs_typing_proto.py, _tdict.py, _ntuple.py, _lazy.py and _attrs.py). -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.Registry

def limits : String := "The objects are trees: classes by their identity, strings, other values with an equality, a type, a hash and texts, special forms, TypeVar, ParamSpec and TypeVarTuple with a default, tuples, lists, the aliases of typing, types.GenericAlias, unions, ForwardRef and the bare special aliases. repr, str and hash of a value, the compiler for a str, the subscript and `|` of a class are functions from outside, with any result, and have one answer for one object. Subclasses of the classes of typing, a metaclass with its own `==` or hash, and an object that changes while it is looked at are not in the statement. Where two Literal aliases with an argument without a hash are compared inside of a structure, CPython raises a TypeError that the model does not have; the statement about Literal has it. An exception is its class and its text. The callees that are rows of this file are their models, not arbitrary functions."
def entries : List PyLean.Registry.Entry := [
  { id := "typing-questions", pyFile := "Lib/typing.py"
    pyFns := ["_is_param_expr", "_should_unflatten_callable_args", "_is_unpacked_typevartuple", "_is_typevar_like", "_is_dunder"]
    statement := "For every object: _is_param_expr is true exactly for `...`, a tuple, a list, a ParamSpec and a Concatenate alias; _should_unflatten_callable_args exactly for the origin collections.abc.Callable with arguments that are not two of which the first is such an expression; _is_unpacked_typevartuple exactly for Unpack[Ts] of a TypeVarTuple; _is_typevar_like exactly for a TypeVar, a ParamSpec and Unpack[Ts]; _is_dunder exactly for a text that starts and ends with two underscores, which may be the same ones, so '__' is one. 17 wrong functions are refuted."
    source := "Lib/typing.py:210-212, 215-236, 1070-1074, 1077-1078, 1258-1259", status := .proven
    prop := ``AskRow, thm := some ``askRow_proven, notes := limits },
  { id := "typing-convert-check", pyFile := "Lib/typing.py"
    pyFns := ["_make_forward_ref", "_type_convert", "_type_check"]
    statement := "_make_forward_ref: a str that compiles gives a ForwardRef with the text and the flags of the call; its module and owner are those of the parent reference, or those of the call where the parent has None or there is no parent; a SyntaxError becomes the SyntaxError with the text of the reference, any other exception passes. _type_convert: None becomes NoneType, a str such a reference with is_class=allow_special_forms, each other object is itself. _type_check: this converted argument, or a TypeError for the first that holds of: an alias of Generic or Protocol (or of ClassVar and Final, by the two options); a bare special form, Generic or Protocol, unless it can stand alone; a tuple, with the first 100 characters of its repr. 18 wrong functions are refuted."
    source := "Lib/typing.py:168-174, 177-207, 996-1005", status := .proven
    prop := ``CheckRow, thm := some ``checkRow_proven, notes := limits },
  { id := "typing-type-repr", pyFile := "Lib/typing.py"
    pyFns := ["_type_repr"]
    statement := "For every object: for a tuple the texts that _type_repr gives for its items, joined by ', ', in square brackets; for an object of typing its repr; for a class its name with the module, or without it for builtins; for `...` three dots; for any other object what annotationlib.type_repr gives. The first exception of an item passes. Five wrong functions are refuted."
    source := "Lib/typing.py:239-250", status := .proven
    prop := ``TypeReprRow, thm := some ``typeReprRow_proven, notes := limits },
  { id := "typing-argument-lists", pyFile := "Lib/typing.py"
    pyFns := ["_unpack_args", "_flatten_literal_params", "_deduplicate"]
    statement := "_unpack_args: each argument like *tuple[int, str] gives its items in its place, one like *tuple[int, ...] stays, each other argument stays, in the order of the arguments; the first exception of __typing_unpacked_tuple_args__ passes. _flatten_literal_params: each Literal alias gives its arguments in its place. _deduplicate, for every type of items with any hash and any `==` that is an equivalence: a dict with the items that are not equal to an earlier one, in order; if an item has no hash, the exception of the first such item, but with unhashable_fallback and a TypeError a list of the same items. 18 wrong functions are refuted."
    source := "Lib/typing.py:356-364, 366-378, 380-388", status := .proven
    prop := ``ListRow, thm := some ``listRow_proven, notes := limits },
  { id := "typing-specialization-count", pyFile := "Lib/typing.py"
    pyFns := ["_check_generic_specialization"]
    statement := "For every class and number of arguments: a TypeError for a class without parameters; no error for as many arguments as parameters, or for fewer where the first parameter without an argument has a default; else a TypeError with the two numbers, where parameters with a default do not count if there are too few arguments. Seven wrong functions are refuted."
    source := "Lib/typing.py:325-353", status := .proven
    prop := ``SpecRow, thm := some ``specRow_proven, notes := limits },
  { id := "typing-subst-one", pyFile := "Lib/typing.py"
    pyFns := ["_typevar_subst", "_paramspec_subst", "_paramspec_prepare_subst"]
    statement := "_typevar_subst: the argument as _type_check gives it, or a TypeError if this is unpacked (Unpack[...] or *tuple[...]). _paramspec_subst: for a list or a tuple the tuple of its items as _type_check gives them; another parameter expression is itself; anything else is a TypeError. _paramspec_prepare_subst, with the ParamSpec at the place k: the arguments, with the default at the end if only that one is missing; a TypeError if there is none for the place k; for the only parameter all arguments as one, unless the first is a parameter expression; a list at the place k becomes a tuple. 19 wrong functions are refuted."
    source := "Lib/typing.py:1081-1087, 1131-1137, 1140-1154", status := .proven
    prop := ``SubstRow, thm := some ``substRow_proven, notes := limits },
  { id := "typing-collect-parameters", pyFile := "Lib/typing.py"
    pyFns := ["_collect_type_parameters"]
    statement := "For all arguments and both options: the exception of the first argument that has one, or else the parameters of the last Generic[...] or Protocol[...] (without validate_all), or without one the parameters of all arguments, each once, in the order of the first appearance. The exceptions: a default after a TypeVarTuple, no default after a default (for bare parameters, with enforce_default_ordering), those of the items of a tuple, and an AttributeError for a new parameter after a Generic[...]. The parameters of an alias are what the function gives for its arguments. A law: without a Generic[...], or with validate_all, a result has no parameter twice and exactly the parameters of the arguments. 11 wrong functions are refuted."
    source := "Lib/typing.py:253-322", status := .proven
    prop := ``CollectRow, thm := some ``collectRow_proven, notes := limits },
  { id := "typing-collect-clean", pyFile := "Lib/typing.py"
    pyFns := ["_collect_type_parameters"]
    statement := "_collect_type_parameters raises no AttributeError, whatever the arguments are. False: Generic[T] and then S inside of the argument list of a Callable."
    source := "Lib/typing.py:253-322", status := .refuted
    prop := ``CollectClean, thm := some ``collectClean_refuted, bug := some "corelibs-typing-collect-tuple-append", notes := limits },
  { id := "typing-typevartuple-prepare", pyFile := "Lib/typing.py"
    pyFns := ["_typevartuple_prepare_subst"]
    statement := "For all parameters, with the TypeVarTuple anywhere among them, and all arguments: a TypeError for a second TypeVarTuple, for a second unpacked tuple of any length, or for too few arguments; else the arguments are cut into three parts, of which the middle one becomes one argument (a list or a tuple as the arguments are), or the unpacked default if it is empty and there is one; with an unpacked tuple of any length its item type stands for the missing arguments before and after it, in the numbers that the code computes. Eight wrong functions are refuted."
    source := "Lib/typing.py:1090-1128", status := .proven
    prop := ``TvtPrepRow, thm := some ``tvtPrepRow_proven, notes := limits },
  { id := "typing-prepare-count-part", pyFile := "Lib/typing.py"
    pyFns := ["_typevartuple_prepare_subst"]
    statement := "After _typevartuple_prepare_subst there is one argument for each parameter, if no argument is an unpacked tuple of any length, or if one is and no argument comes before it that is given to a parameter before the TypeVarTuple, or enough come after it. That this is the largest such class is typing-prepare-law; typing-prepare-count is a call outside of it."
    source := "Lib/typing.py:1090-1128", status := .proven
    prop := ``PrepFullPart, thm := some ``prepFullPart_proven, notes := limits },
  { id := "typing-prepare-count", pyFile := "Lib/typing.py"
    pyFns := ["_typevartuple_prepare_subst"]
    statement := "After _typevartuple_prepare_subst there is one argument for each parameter. False: [T, *Ts, S] with [int, *tuple[str, ...]] leaves S without one."
    source := "Lib/typing.py:1090-1128", status := .refuted
    prop := ``PrepFull, thm := some ``prepFull_refuted, bug := some "corelibs-typing-unbounded-tuple-after-argument", notes := limits },
  { id := "typing-alias-init", pyFile := "Lib/typing.py"
    pyFns := ["_BaseGenericAlias.__init__", "_GenericAlias.__init__", "_AnnotatedAlias.__init__"]
    statement := "_GenericAlias(origin, args, inst=, name=): an exception of _collect_type_parameters for the arguments, where the order of defaults is asked for Generic and Protocol only; else the alias with these fields, where _TypingEllipsis becomes `...` among the arguments. _AnnotatedAlias(origin, metadata): of an Annotated the type in it is the origin, and its metadata come before the new ones. Eight wrong functions are refuted."
    source := "Lib/typing.py:1271-1275, 1391-1403, 2221-2226", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven, notes := limits },
  { id := "typing-forms-one", pyFile := "Lib/typing.py"
    pyFns := ["ClassVar", "Final", "TypeGuard", "TypeForm", "TypeIs", "Required", "NotRequired", "ReadOnly", "Unpack", "NoReturn", "Never", "Self", "LiteralString", "TypeAlias"]
    statement := "ClassVar[x], Final[x], TypeGuard[x], TypeForm[x], TypeIs[x], Required[x], NotRequired[x], ReadOnly[x] and Unpack[x], for every x: the alias of the form with x as _type_check gives it, with special forms for ClassVar and Final only, and with the text of the form in the TypeError; for Unpack the alias is an _UnpackGenericAlias. NoReturn, Never, Self, LiteralString and TypeAlias have a constant body: a TypeError with the name for every x, which is not looked at. 15 wrong functions are refuted."
    source := "Lib/typing.py:623-638, 644-665, 669-685, 689-712, 716-735, 738-757, 804-817, 847-899, 903-924, 928-993, 1777-1824, 3414-3434, 3438-3453, 3457-3473", status := .proven
    prop := ``OneRow, thm := some ``oneRow_proven, notes := limits },
  { id := "typing-forms-more", pyFile := "Lib/typing.py"
    pyFns := ["Optional", "Concatenate", "Annotated"]
    statement := "Optional[x]: Union of x as _type_check gives it, and NoneType. Concatenate[...]: the last parameter must be `...` or a ParamSpec and stays, the others are what _type_check gives; else a TypeError. Annotated[t, m, ...]: the alias of t as _type_check gives it, with special forms, and the metadata as they are; fewer than two parameters, or *Ts as the first, are a TypeError. Laws: Annotated[Annotated[t, x...], y...] is Annotated[t, x..., y...]; Optional[x] is Union[x, None]. 14 wrong functions are refuted."
    source := "Lib/typing.py:760-763, 821-843, 2264-2321", status := .proven
    prop := ``MoreRow, thm := some ``moreRow_proven, notes := limits },
  { id := "typing-literal", pyFile := "Lib/typing.py"
    pyFns := ["Literal", "_LiteralGenericAlias.__eq__", "_value_and_type_iter"]
    statement := "Literal[...], for all values: the arguments of each Literal among them in its place, and of these the ones that are not equal, with one type, to an earlier one, also if one has no hash. `==` of two such aliases: true exactly if each argument of one is equal to one of the other with the same type, so the order and the number have no effect, and 1 and True differ; a TypeError if an argument has no hash, so that Literal[[]] == Literal[[]] raises. Nine wrong functions are refuted."
    source := "Lib/typing.py:767-800, 1752-1753, 1757-1761", status := .proven
    prop := ``LiteralRow, thm := some ``literalRow_proven, notes := limits ++ " The TypeError of Literal[[]] == Literal[[]] is in the statement and is not reported as a bug: Literal accepts such values only so that they can be written (gh-88167)." },
  { id := "typing-special-getitem", pyFile := "Lib/typing.py"
    pyFns := ["_SpecialGenericAlias.__getitem__", "_SpecialGenericAlias.copy_with", "_CallableType.copy_with", "_CallableType.__getitem__", "_CallableType.__getitem_inner__", "_TupleType.__getitem__"]
    statement := "List[...], Dict[...] and the like: the items as _type_check gives them, the last defaults for missing ones, and with the right number the alias of the origin with the name and _inst of the special alias (copy_with); else a TypeError with the numbers. Callable[a, r]: a tuple of two, else a TypeError; r as _type_check gives it, before the arguments, each as _type_convert gives it; `...` and a parameter expression stay one argument; the alias is a _CallableGenericAlias. Tuple[...]: `...` is good only as the last of two or more. 19 wrong functions are refuted."
    source := "Lib/typing.py:1604-1625, 1627-1629, 1669-1671, 1673-1685, 1688-1698, 1703-1712", status := .proven
    prop := ``SgaRow, thm := some ``sgaRow_proven, notes := limits },
  { id := "typing-copy-with", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.copy_with", "_ConcatenateGenericAlias.copy_with", "_AnnotatedAlias.copy_with"]
    statement := "copy_with(args) of a _GenericAlias: a new alias with the same class, origin, name and _inst and these arguments; of Concatenate: a tuple if the last argument is a list or a tuple, and the arguments of a Concatenate in its place if the last one is one; of an _AnnotatedAlias: one with the only argument as the origin and the same metadata, or an AssertionError for another number. Seven wrong functions are refuted."
    source := "Lib/typing.py:1543-1544, 1768-1773, 2228-2231", status := .proven
    prop := ``CopyRow, thm := some ``copyRow_proven, notes := limits },
  { id := "typing-alias-getitem", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__getitem__", "_GenericAlias._determine_new_args", "_GenericAlias._make_substitution", "_UnpackGenericAlias.__getitem__", "_UnpackGenericAlias.__typing_is_unpacked_typevartuple__"]
    statement := "alias[args], for every alias and all arguments: Unpack[Ts][x] is x; an alias of Generic or Protocol, or without type parameters, is a TypeError; the arguments are converted and unpacked and go through __typing_prepare_subst__ of each parameter in order; with one for each parameter, all parameters are replaced at the same time in the tree of the arguments: a class stays, *Ts and the tuple of a ParamSpec in Callable are taken apart, a tuple is replaced in each item, and an inner alias is subscripted with the values of its own parameters; else a TypeError with the two numbers. Stated as an inductive relation on trees, sound and complete for the function. 14 wrong functions are refuted, one of which replaces the parameters one after the other."
    source := "Lib/typing.py:1421-1450, 1452-1479, 1481-1541, 1833-1836, 1850-1853", status := .proven
    prop := ``GetRow, thm := some ``getRow_proven, notes := limits },
  { id := "typing-class-getitem", pyFile := "Lib/typing.py"
    pyFns := ["_generic_class_getitem"]
    statement := "cls[args]: for Generic and Protocol at least one argument, all of them type variables (or *Ts) and each once, and the alias of these; for a subclass __typing_prepare_subst__ of each of its __parameters__ in order, the check of the number, and the alias of the arguments, where that of a TypeVarTuple is taken apart. The arguments are converted first. Eight wrong functions are refuted."
    source := "Lib/typing.py:1158-1215", status := .proven
    prop := ``ClassRow, thm := some ``classRow_proven, notes := limits ++ " The note that is added to the AttributeError of a class without __parameters__, if it has another __init_subclass__, is not in the statement." },
  { id := "typing-reduce-origin-args", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__reduce__", "_CallableGenericAlias.__reduce__", "_AnnotatedAlias.__reduce__", "get_origin", "get_args"]
    statement := "__reduce__ gives operator.getitem and two arguments: the special alias of the name, or the origin without a name, and the only argument (if it is no tuple) or the tuple of them; for Callable the arguments as a list, or the one parameter expression, and the result; for Annotated the form, and the type before the metadata. get_origin: Annotated; the origin of an alias or a special alias; Generic for itself; Union for a union; None for each other object. get_args: the type and the metadata of Annotated; the arguments, for Callable with the list of all but the last; those of a union; () for each other object. 13 wrong functions are refuted."
    source := "Lib/typing.py:1558-1566, 1661-1665, 2239-2242, 2556-2583, 2586-2609", status := .proven
    prop := ``PartsRow, thm := some ``partsRow_proven, notes := limits ++ " P.args and P.kwargs are no objects of the model." },
  { id := "typing-strip-annotations", pyFile := "Lib/typing.py"
    pyFns := ["_strip_annotations", "_rebuild_generic_alias"]
    statement := "For every tree: Annotated gives what its type gives; Required, NotRequired and ReadOnly what their argument gives; an alias or a union is itself if its arguments are equal to what they give, else a new one: by copy_with, by the subscript of the origin (where a flat Callable gets its list back, and Unpack an unpacked one), or by `|` from the left; each other object is itself; the first exception passes. Stated as an inductive relation. Seven wrong functions are refuted."
    source := "Lib/typing.py:426-434, 2531-2553", status := .proven
    prop := ``StripRow, thm := some ``stripRow_proven, notes := limits },
  { id := "typing-strip-clean", pyFile := "Lib/typing.py"
    pyFns := ["_strip_annotations"]
    statement := "_strip_annotations leaves no Annotated in a type. False: Z[[Annotated[int, 1]]] for a class with a ParamSpec stays as it is."
    source := "Lib/typing.py:2531-2553", status := .refuted
    prop := ``StripClean, thm := some ``stripClean_refuted, bug := some "corelibs-typing-hints-paramspec-list", notes := limits },
  { id := "typing-union-operators", pyFile := "Lib/typing.py"
    pyFns := ["_SpecialForm.__or__", "_SpecialForm.__ror__", "_GenericAlias.__or__", "_GenericAlias.__ror__", "_SpecialGenericAlias.__or__", "_SpecialGenericAlias.__ror__"]
    statement := "self | other is Union[self, other], and other | self is Union[other, self], with the operands in this order: the arguments of a union in its place, each as _type_check gives it, but a class, None and an alias of a class as they are; of equal ones the first; one alone is no union. The classes have one body. That the same is so for a NewType is typing-newtype-or. Seven wrong functions are refuted."
    source := "Lib/typing.py:561-565, 1414-1418, 1644-1648", status := .proven
    prop := ``OrRow, thm := some ``orRow_proven, notes := limits ++ " Union[...] itself is the C code of Objects/unionobject.c, described here for these operands." },
  { id := "typing-tp-cache", pyFile := "Lib/typing.py"
    pyFns := ["_tp_cache"]
    statement := "The wrapped function, for every function, hash and `==`: with an equal key in the cache its value and no call; else one call, whose value is kept, up to 128 of them, the least recently used one first out; after a TypeError of the hash or of the function the function is called again and this outcome, a value or an exception, is the result and is not kept; another exception passes. Seven wrong functions are refuted."
    source := "Lib/typing.py:395-423", status := .proven
    prop := ``CacheRow, thm := some ``cacheRow_proven, notes := limits ++ " The key is the argument: with typed=False a lone int or str is its own key and any other object is in a tuple, so 1 and True are two keys, but Annotated[int, 1] and Annotated[int, True] are one, and List of the second gives the alias of the first if that was made before (compare gh-112618). The function does not call the wrapper again while it runs. The decorator itself is typing-tp-cache-decorator." },
  { id := "typing-cache-order", pyFile := "Lib/typing.py"
    pyFns := ["_tp_cache", "_SpecialGenericAlias.__getitem__"]
    statement := "What X[b][args] is does not depend on an earlier X[a], for a special alias X. False: List[Union[List[T], S]] and then List[Union[S, List[T]]][int, str], since the two unions are equal and the cache gives the first alias, whose type parameters have another order."
    source := "Lib/typing.py:253-322, 395-423, 1604-1625", status := .refuted
    prop := ``CacheOrder, thm := some ``cacheOrder_refuted, bug := some "corelibs-typing-cache-union-parameter-order", notes := limits },
  { id := "typing-generic-init-subclass", pyFile := "Lib/typing.py"
    pyFns := ["_generic_init_subclass"]
    statement := "super().__init_subclass__ first, whose exception passes; then a TypeError for plain Generic among the bases as they were written, or, if these are not kept, among __bases__ (not for the class Protocol, nor for a TypedDict); then __parameters__: () without written bases, else those of _collect_type_parameters with validate_all; with one Generic[...] or Protocol[...] its own ones, and a TypeError if one of the others is not listed there; a TypeError for two of these. Seven wrong functions are refuted."
    source := "Lib/typing.py:1218-1255", status := .proven
    prop := ``InitSubRow, thm := some ``initSubRow_proven, notes := limits ++ " super().__init_subclass__ is given by its outcome; the difftest checks that it gets the same arguments." },
  { id := "typing-eval-type", pyFile := "Lib/typing.py"
    pyFns := ["_eval_type", "evaluate_forward_ref"]
    statement := "The two functions call each other; the statement is a relation for all calls, and the model is sound and complete for it: the function ends with r exactly if the relation gives r. _eval_type: a ForwardRef by evaluate_forward_ref, with the globals of its module where these are preferred, and the type parameters of the owner in them; an alias or a union is itself if its arguments are equal to their values, else a new one; a str in an alias of a class is a ForwardRef with the module and owner of the parent. evaluate_forward_ref: the text for STRING; the reference itself if its text is guarded; a value that is a ForwardRef for FORWARDREF; else _eval_type of the value with the text guarded and the reference as the parent. Wrong functions (14) are refuted."
    source := "Lib/typing.py:450-502, 1008-1067", status := .proven
    prop := ``EvalRow, thm := some ``evalRow_proven, notes := limits ++ " ForwardRef.evaluate and __resolved_str__ of annotationlib are functions from outside, with any result. An owner is a true object. A call that does not end has no result; RecursionError is not modelled." },
  { id := "typing-nested-text", pyFile := "Lib/typing.py"
    pyFns := ["_eval_type"]
    statement := "If list['X'] as the value of a reference can be evaluated, then list[list['X']] can. False: the inner str does not get the module of the reference."
    source := "Lib/typing.py:450-502", status := .refuted
    prop := ``NestedText, thm := some ``nestedText_refuted, bug := some "corelibs-typing-nested-forward-ref-module", notes := limits },
  { id := "typing-special-form-methods", pyFile := "Lib/typing.py"
    pyFns := ["_Final.__init_subclass__", "_SpecialForm.__init__", "_SpecialForm.__getattr__", "_SpecialForm.__mro_entries__", "_SpecialForm.__repr__", "_SpecialForm.__reduce__", "_SpecialForm.__call__", "_SpecialForm.__instancecheck__", "_SpecialForm.__subclasscheck__", "_SpecialForm.__getitem__", "_TypedCacheSpecialForm.__getitem__", "_TypeFormForm.__call__"]
    statement := "_Final.__init_subclass__: a TypeError unless there is a keyword _root. A new form keeps the function and has its name and docstring. __getattr__: the name for __name__ and __qualname__, else an AttributeError with the attribute. repr is 'typing.' and the name, __reduce__ the name; __mro_entries__, a call, isinstance and issubclass are TypeErrors with the repr, whatever the arguments are; TypeForm(x) is x (constant bodies). __getitem__: one call of the function with the form and the parameters as one argument; for Literal and Annotated a tuple as so many arguments. 22 wrong functions are refuted."
    source := "Lib/typing.py:510-512, 538-541, 543-547, 549-550, 552-553, 555-556, 558-559, 567-568, 570-571, 573-575, 579-582, 588-589", status := .proven
    prop := ``FormsRow, thm := some ``formsRow_proven, notes := limits ++ " The cache of _SpecialForm.__getitem__ is typing-tp-cache; this statement is about the function under it." },
  { id := "typing-any", pyFile := "Lib/typing.py"
    pyFns := ["_AnyMeta.__instancecheck__", "_AnyMeta.__repr__", "Any.__new__"]
    statement := "For Any itself: isinstance(x, Any) and Any(...) are TypeErrors for all arguments, and repr is typing.Any. For a subclass: what type.__instancecheck__, type.__repr__ and the next __new__ give, where the last gets the class alone and none of the arguments. Nine wrong functions are refuted."
    source := "Lib/typing.py:593-596, 598-601, 616-619", status := .proven
    prop := ``AnyRow, thm := some ``anyRow_proven, notes := limits ++ " The methods of the base classes are functions from outside, with any result." },
  { id := "typing-base-alias", pyFile := "Lib/typing.py"
    pyFns := ["_BaseGenericAlias.__init__", "_BaseGenericAlias.__call__", "_BaseGenericAlias.__getattr__", "_BaseGenericAlias.__setattr__", "_BaseGenericAlias.__instancecheck__", "_BaseGenericAlias.__subclasscheck__", "_BaseGenericAlias.__dir__", "_AnnotatedAlias.__getattr__"]
    statement := "alias(*args, **kw): without _inst a TypeError with the names; else the origin is called with the same arguments, its exception passes, the attribute __orig_class__ of the result is set to the alias, an Exception of this is dropped and any other BaseException passes. __getattr__: for __name__ and __qualname__ the name of the alias, or without one that of the origin ('Annotated' for an _AnnotatedAlias); a dunder, or an alias without __origin__, is an AttributeError; else the attribute of the origin. __setattr__: a dunder and _name, _inst, _nparams, _defaults go to the alias, each other name to the origin. __instancecheck__ asks __subclasscheck__ about type(obj), which is a TypeError always. __dir__: the names of the alias and those of the origin that are no dunders, each once, in some order. __init__ keeps its three arguments; typing-alias-attributes has all its assignments. Wrong functions are refuted."
    source := "Lib/typing.py:1271-1275, 1277-1288, 1322-1330, 1332-1336, 1338-1339, 1341-1343, 1345-1347, 2253-2256", status := .proven
    prop := ``BaseRow, thm := some ``baseRow_proven, notes := limits ++ " The call of the origin, getattr and setattr are functions from outside, with any result." },
  { id := "typing-special-alias", pyFile := "Lib/typing.py"
    pyFns := ["_SpecialGenericAlias.__init__", "_SpecialGenericAlias.__repr__", "_SpecialGenericAlias.__subclasscheck__", "_SpecialGenericAlias.__reduce__"]
    statement := "A new special alias has the given arguments, the name of the class if none is given, and the docstring 'Deprecated alias to' with the qualified name, after the module if this is not builtins. repr is 'typing.' and the name; __reduce__ gives the name. issubclass(c, alias): of the two origins for a special alias, of c and the origin for an object that is no alias, and a TypeError for an alias with arguments. Nine wrong functions are refuted."
    source := "Lib/typing.py:1592-1601, 1631-1632, 1634-1639, 1641-1642", status := .proven
    prop := ``SaRow, thm := some ``saRow_proven, notes := limits },
  { id := "typing-mro-entries", pyFile := "Lib/typing.py"
    pyFns := ["_BaseGenericAlias.__mro_entries__", "_GenericAlias.__mro_entries__", "_AnnotatedAlias.__mro_entries__"]
    statement := "For all bases. Annotated[C, ...] gives C. An alias of a special form is a TypeError. A named alias (List[int]): its origin, if no base is equal to it, and then Generic, unless after the alias comes another alias, a class under Generic, or an object whose __mro_entries__ gives a tuple with one; an exception of this method passes; a ValueError if the alias is not among the bases. Generic[...]: nothing beside Protocol or before another alias, else Generic. Each other alias: its origin. 9 wrong functions are refuted."
    source := "Lib/typing.py:1290-1320, 1568-1581, 2258-2259", status := .proven
    prop := ``MroRow, thm := some ``mroRow_proven, notes := limits ++ " issubclass(b, Generic) and the __mro_entries__ of a base are functions from outside; the second is given the bases, does not change them, and has one answer for each object." },
  { id := "typing-alias-repr", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__repr__", "_CallableGenericAlias.__repr__", "_UnpackGenericAlias.__repr__", "_AnnotatedAlias.__repr__"]
    statement := "For every alias: 'typing.' and its name, or without one the origin by _type_repr, and in brackets the arguments by _type_repr with ', ' between them, or () without any. Callable, unless the first of two arguments is a parameter expression, has the texts of all but the last in brackets of their own; Unpack writes 'typing.Unpack' and its first argument; Annotated writes the type by _type_repr and the metadata by repr. The first exception passes. Seven wrong functions are refuted."
    source := "Lib/typing.py:1546-1556, 1652-1659, 1828-1831, 2233-2237", status := .proven
    prop := ``RepRow, thm := some ``repRow_proven, notes := limits },
  { id := "typing-alias-eq-hash", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__eq__", "_GenericAlias.__hash__", "_AnnotatedAlias.__eq__", "_AnnotatedAlias.__hash__"]
    statement := "_GenericAlias.__eq__: NotImplemented for an object that is no alias of typing; else that the origins are equal and the tuples of the arguments are, where Annotated[C, ...] has the one argument C. _AnnotatedAlias.__eq__: NotImplemented for all but an Annotated; else that the types are equal and the tuples of the metadata. The hashes are those of the pair of the origin and the arguments, or the metadata. 11 wrong functions are refuted."
    source := "Lib/typing.py:1405-1409, 1411-1412, 2244-2248, 2250-2251", status := .proven
    prop := ``EqRow, thm := some ``eqRow_proven, notes := limits },
  { id := "typing-eq-transitive", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__eq__", "_AnnotatedAlias.__eq__"]
    statement := "a == b and b == c give a == c for the objects of typing. False: Annotated[list, 1] == List[list] == Annotated[list, 2]."
    source := "Lib/typing.py:1405-1409, 2221-2226, 2244-2248", status := .refuted
    prop := ``EqTrans, thm := some ``eqTrans_refuted, bug := some "corelibs-typing-alias-equals-annotated", notes := limits },
  { id := "typing-unpack-iter-hash", pyFile := "Lib/typing.py"
    pyFns := ["_UnpackGenericAlias.__typing_unpacked_tuple_args__", "_GenericAlias.__iter__", "_LiteralGenericAlias.__hash__"]
    statement := "__typing_unpacked_tuple_args__ of Unpack[a]: the arguments of a, if it is an alias of tuple; a TypeError for an alias of anything else; None for each other a. Iteration of an alias gives one item, Unpack[alias], or its exception. The hash of a Literal alias: the TypeError of the first argument without a hash, else the hash of the set of its pairs. A law: Literal aliases that are equal have one hash, for each hash of sets that agrees on equal sets. Nine wrong functions are refuted."
    source := "Lib/typing.py:1583-1584, 1763-1764, 1838-1847", status := .proven
    prop := ``UnpackedRow, thm := some ``unpackedRow_proven, notes := limits ++ " An _AnnotatedAlias has __iter__ = None and is not iterable." },
  { id := "typing-decorators", pyFile := "Lib/typing.py"
    pyFns := ["_deprecation_warning_for_no_type_params_passed", "cast", "assert_type", "reveal_type", "assert_never", "_overload_dummy", "final", "override", "disjoint_base", "is_protocol", "get_protocol_members", "is_typeddict", "dataclass_transform", "_pickle_psargs", "_pickle_pskwargs"]
    statement := "final and override: one assignment of the value True to the attribute with the name __final__ or __override__, whose AttributeError or TypeError is dropped and each other exception passes, and the object itself. disjoint_base: the same with __disjoint_base__, and every exception passes. assert_never: an AssertionError with the repr, cut after 100 characters. is_protocol: False for no class; the value of _is_protocol if it is false; else whether it is not Protocol. get_protocol_members: the set of __protocol_attrs__, or a TypeError with the repr. dataclass_transform: one assignment, to __dataclass_transform__, of the dict with the six keys, and the object itself. cast, assert_type, reveal_type (which prints the name of the class), _overload_dummy, is_typeddict, the two pickle functions and the warning have constant bodies. Wrong functions are refuted."
    source := "Lib/typing.py:437-447, 1975-1976, 1980-1981, 2369-2377, 2380-2393, 2612-2627, 2633-2655, 2694-2700, 2764-2797, 2800-2820, 3694-3710, 3718-3799, 3805-3837, 3840-3858, 3861-3877", status := .proven
    prop := ``DecoRow, thm := some ``decoRow_proven, notes := limits ++ " getattr, setattr, repr, isinstance and the stream are outside; assert_never is given the outcome of repr. reveal_type prints to sys.stderr." },
  { id := "typing-stubs", pyFile := "Lib/typing.py"
    pyFns := ["SupportsInt.__int__", "SupportsFloat.__float__", "SupportsComplex.__complex__", "SupportsBytes.__bytes__", "SupportsIndex.__index__", "SupportsAbs.__abs__", "SupportsRound.__round__", "IO.mode", "IO.name", "IO.close", "IO.closed", "IO.fileno", "IO.flush", "IO.isatty", "IO.read", "IO.readable", "IO.readline", "IO.readlines", "IO.seek", "IO.seekable", "IO.tell", "IO.truncate", "IO.writable", "IO.write", "IO.writelines", "IO.__enter__", "IO.__exit__", "BinaryIO.write", "BinaryIO.__enter__", "TextIO.buffer", "TextIO.encoding", "TextIO.errors", "TextIO.line_buffering", "TextIO.newlines", "TextIO.__enter__", "_IdentityCallable.__call__"]
    statement := "These 36 functions have the constant body `pass` or `...`: each gives None for every object and all arguments, looks at none of them, raises nothing and changes no attribute. So `with` of an IO that does not override __enter__ binds None and not the file. A function that raises NotImplementedError, one that clears the attributes, and one that gives its argument are refuted for each."
    source := "Lib/typing.py:2939-2940, 2950-2951, 2961-2962, 2972-2973, 2983-2984, 2994-2995, 3005-3006, 3561-3642, 3650-3656, 3664-3691, 3714-3715", status := .proven
    prop := ``StubRow, thm := some ``stubRow_proven, notes := "The bodies are constant. A call with a wrong number of arguments is a TypeError of the call itself and not in the statement." },
  { id := "typing-overload", pyFile := "Lib/typing.py"
    pyFns := ["overload", "get_overloads", "clear_overloads"]
    statement := "The registry before and after overload(f), for every registry and f: for the module, the qualified name and the first line of f (of f.__func__ if it has one) the function is f, in the place of an earlier one with this line or at the end; all else is as before; without __module__ nothing changes; without __qualname__ or __code__ the dicts up to there are made. get_overloads(f): the functions of its module and name in the order of the dict, [] if there are none, an AttributeError without __module__, or without __qualname__ if the module is known. clear_overloads leaves nothing. Seven wrong functions are refuted."
    source := "Lib/typing.py:2707-2744, 2747-2756, 2759-2761", status := .proven
    prop := ``OverloadRow, thm := some ``overloadRow_proven, notes := limits ++ " __module__ and __qualname__ are strings, and co_firstlineno an int. The result of overload is in typing-decorator-results." },
  { id := "typing-newtype", pyFile := "Lib/typing.py"
    pyFns := ["NewType.__init__", "NewType.__mro_entries__", "NewType.__repr__", "NewType.__reduce__"]
    statement := "NewType(name, tp), for every name and tp: __qualname__ is the name, __name__ the part after its last dot, __supertype__ is tp, and __module__ is that of the caller, or that of the class if this is typing. repr is the module, a dot and the qualified name; __reduce__ gives the qualified name. A class with it among its bases is a TypeError with the name of the class, its repr, and __name__. Nine wrong functions are refuted."
    source := "Lib/typing.py:3500-3508, 3510-3523, 3525-3526, 3528-3529", status := .proven
    prop := ``NewTypeRow, thm := some ``newTypeRow_proven, notes := limits ++ " The name is a str. _caller gives a str here; its None, for a platform without the functions of sys for frames, would be __module__. __mro_entries__ gives one class, whose __init_subclass__ raises; the statement is about the class statement." },
  { id := "typing-type-params-scope", pyFile := "Lib/typing.py"
    pyFns := ["_add_type_params_to_scope"]
    statement := "For each name n, the value of n in the new globals and in the new locals. Not in a class: the last type parameter with this name, and nothing in the locals. In a class: the same with the first one, if the name is not in the globals; a name that is there keeps both values. Each other name keeps both. Three wrong functions are refuted."
    source := "Lib/typing.py:2519-2528", status := .proven
    prop := ``ScopeRow, thm := some ``scopeRow_proven, notes := limits ++ " Without type parameters the two dicts themselves are given back, else copies; the difftest checks this, that the arguments are not changed, and the order of the keys." },
  { id := "typing-get-type-hints", pyFile := "Lib/typing.py"
    pyFns := ["get_type_hints"]
    statement := "For a class: {} with __no_type_check__; else one dict of the annotations of all classes of the MRO from the last to the first, where a name keeps the place of its first appearance and has the value of its last. The annotations of a class are evaluated with globalns, or the dict of the module of that class, and localns, or vars of that class; if neither is given the two are exchanged, so that the module comes before the class; its type parameters are added to them. A str is a ForwardRef for a class attribute; the value is what _eval_type gives with the format, the object as the owner and the globals of the module of a reference preferred; None becomes NoneType. For STRING the annotations stay as they are; else, without include_extras, each value goes through _strip_annotations. For another object: {} with __no_type_check__; a TypeError for one without annotations that is no module, not callable and has neither __annotations__ nor __annotate__; else the values in the order of the annotations, with globalns, or the dict of a module, or __globals__ of the last object that __wrapped__ leads to (a ValueError for a loop); localns is by default the same; a str is an argument if the object is no module. Every first exception passes. Eleven wrong functions are refuted."
    source := "Lib/typing.py:2396-2514", status := .proven
    prop := ``HintsRow, thm := some ``hintsRow_proven, notes := limits ++ " annotationlib.get_annotations, vars, __module__ with sys.modules, __type_params__ and __wrapped__ are given with the object; the annotations are a dict with str keys, so no name comes twice. ForwardRef.evaluate is outside, as in typing-eval-type. format=None is in typing-decorator-results. A format other than VALUE, FORWARDREF and STRING is refused by get_annotations; this is not tested." },
  { id := "typing-no-type-check", pyFile := "Lib/typing.py"
    pyFns := ["no_type_check"]
    statement := "The result is the object that was given; and the assignments, each with its object, the name __no_type_check__ and the value True, in order, and the exception. For a class, for each attribute in the order of dir whose __qualname__ is that of the class, a dot and its __name__, and whose __module__ is that of the class: a function itself; the function of a bound method; for a class what the same call gives; nothing for another object. An exception of the reading of an attribute, or of an assignment to a function that is no TypeError, ends the call. Then the object itself, where a TypeError of the assignment is dropped and each other exception passes. It is proven that there is one function that does this for every object. Wrong functions, such as one that gives None or assigns False, are refuted."
    source := "Lib/typing.py:2658-2691", status := .proven
    prop := ``NtcRow, thm := some ``ntcRow_proven, notes := "The object is a finite tree of attributes; a class that has itself as an attribute with a fitting name is outside. The outcome of the reading of an attribute is one for all of getattr, __qualname__, __name__ and __module__." },
  { id := "typing-protocol-helpers", pyFile := "Lib/typing.py"
    pyFns := ["_get_protocol_attrs", "_no_init_or_replace_init", "_caller", "_allow_reckless_class_checks", "_lazy_load_getattr_static", "_type_check_issubclass_arg_1"]
    statement := "_get_protocol_attrs: a name is in the set exactly if a class of the MRO but the last, not called Protocol or Generic, has it in __dict__ or in its annotations (after an Exception those of annotationlib as forward references), it does not start with _abc_, and it is none of the 27 excluded names; the first exception passes. _no_init_or_replace_init: a TypeError for a protocol; nothing for a class with another __init__; else the first other __init__ in the MRO, or object.__init__, is assigned to the class and called with the same arguments. _caller: the name of the module of the frame depth + 1, or the default for None and an empty name; without the function for this, __name__ of the globals of that frame or the default; None if this is missing or there is no such frame. _allow_reckless_class_checks: true exactly if _caller for the same depth gives abc, _py_abc, functools or None. _lazy_load_getattr_static: the import once, whose value is cached and whose exception is not. _type_check_issubclass_arg_1: a TypeError exactly for an argument that is no class. Wrong functions (19) are refuted."
    source := "Lib/typing.py:1860-1899, 1902-1928, 1931-1940, 1942-1950, 1965-1970, 1996-2010", status := .proven
    prop := ``HelpRow, thm := some ``helpRow_proven, notes := "What is read of a class is given: the dicts and annotations of its MRO, _is_protocol, __init__. An exception is of the class named in the except clause or of no subclass of it. The set is unordered. The assignment to cls.__init__ does not fail." },
  { id := "typing-protocol-meta", pyFile := "Lib/typing.py"
    pyFns := ["_ProtocolMeta.__new__", "_ProtocolMeta.__init__", "_ProtocolMeta.__subclasscheck__", "_ProtocolMeta.__instancecheck__"]
    statement := "__new__: with Protocol among the bases, but for the class Protocol itself, the first base that is not object, Generic, one of the allowed classes of the standard library or a protocol is a TypeError with its repr; else ABCMeta.__new__ with the same arguments. __init__: that of ABCMeta, then __protocol_attrs__ for a protocol only. issubclass: for Protocol that of type; for a class that is no protocol, or if the caller is an allowed module, that of ABCMeta; else a TypeError for one that is not runtime-checkable, the DeprecationWarning for an inherited mark, a TypeError with the sorted members that are no methods if the class has the hook of a protocol, and that of ABCMeta; before both TypeErrors an argument that is no class is another TypeError. isinstance: the same start, but the allowed modules are asked only for a protocol that is not runtime-checkable; after the warning true if ABCMeta says so; else false exactly if the first member that is missing (AttributeError), or is None and a method, comes before any other exception, which passes. Wrong functions (19) are refuted."
    source := "Lib/typing.py:1953-1962, 2016-2033, 2035-2038, 2040-2074, 2076-2119", status := .proven
    prop := ``MetaRow, thm := some ``metaRow_proven, notes := limits ++ " The flags of the class, _allow_reckless_class_checks, warnings.warn, getattr_static and the checks of type and ABCMeta are given by their outcomes, any one of them an exception; the difftest checks the arguments they get. The members come in the order of the set." },
  { id := "typing-protocol-hook", pyFile := "Lib/typing.py"
    pyFns := ["_proto_hook", "Protocol.__init_subclass__", "runtime_checkable"]
    statement := "_proto_hook: NotImplemented for a class without its own true _is_protocol; else for each member the first class of the MRO of the other class that has it in __dict__ (or, if the other class is a protocol, in its annotations) decides; NotImplemented for a member that is None there or in no class; True if all are found; an exception of the annotations passes. __init_subclass__: what is assigned to _is_protocol, to the mark of an inherited runtime protocol, to __subclasshook__ and to __init__, for all cases. runtime_checkable: a TypeError for a class that is no protocol, and nothing is assigned; else _is_runtime_protocol is True, an existing mark becomes False, and __non_callable_proto_members__ has the members that are not callable; an Exception of a member is a TypeError with its name, any other passes, and the members before it stay in the set. Wrong functions (13) are refuted."
    source := "Lib/typing.py:2123-2149, 2189-2207, 2324-2366", status := .proven
    prop := ``HookRow, thm := some ``hookRow_proven, notes := limits ++ " What is read of the classes is given; the assignments do not fail. runtime_checkable is stated for a class; issubclass refuses any other argument. The difftest also checks that nothing else is assigned; the result is in typing-decorator-results." },
  { id := "typing-typeddict", pyFile := "Lib/typing.py"
    pyFns := ["_get_typeddict_qualifiers", "_TypedDictMeta.__new__", "_TypedDictMeta.__subclasscheck__", "TypedDict"]
    statement := "The qualifiers of an annotation: Annotated is passed through, Required, NotRequired and ReadOnly each give one and are passed through, anything else ends the list; after the qualifier of such an alias that has not exactly one argument comes the ValueError of the unpacking. The class: a TypeError for a base that is neither a TypedDict nor Generic, then for closed (not None) with extra_items; the exceptions of the creation, of the own annotations and of _type_check pass. For each name: it is required or optional as the last base with it says, unless there is an own annotation, which decides by Required, NotRequired or else total; read-only or mutable if any base has it so, unless there is an own annotation, which decides by ReadOnly; the first own annotation that is read-only for a name that a base has as mutable is a TypeError. No name is required and optional, so the assertion never fails. Generic is a base if a base is a subclass of it. The attributes of the class are __total__, __closed__ and __extra_items__ as the arguments say, __orig_bases__ if the namespace has none, the bases (Generic, dict) or (dict,), and the sets. The new __annotate__ gives, for each format, one dict of the annotations of the bases and then the own ones. TypedDict(...) calls the metaclass without bases with dict(fields), the module of the caller and the options as they are, and __orig_bases__ is (TypedDict,). issubclass is a TypeError. Wrong functions, also one for each lost attribute, are refuted."
    source := "Lib/typing.py:3154-3173, 3177-3305, 3309-3311, 3316-3407", status := .proven
    prop := ``TdRow, thm := some ``tdRow_proven, notes := limits ++ " type.__new__, annotationlib and _caller are given by their outcomes. total is its truth. The own annotations are a dict. That the sets are frozensets is no part of the model, which has lists of the names. A class body that itself defines a name __annotate__ hides the one that is made here; the test has the own function as the compiler stores it." },
  { id := "typing-typeddict-readonly", pyFile := "Lib/typing.py"
    pyFns := ["_TypedDictMeta.__new__"]
    statement := "No key is in __readonly_keys__ and in __mutable_keys__, if this is so for each base. False: one base with a: ReadOnly[int] and one with a: int. This is the finding of python/cpython#164246."
    source := "Lib/typing.py:3225-3235", status := .refuted
    prop := ``ReadOnlyOrMutable, thm := some ``readOnlyOrMutable_refuted, bug := some "corelibs-typing-typeddict-readonly-and-mutable", notes := limits },
  { id := "typing-namedtuple", pyFile := "Lib/typing.py"
    pyFns := ["_make_nmtuple", "_make_eager_annotate", "NamedTupleMeta.__new__", "NamedTuple", "_namedtuple_mro_entries"]
    statement := "_make_nmtuple hands its arguments to collections.namedtuple and gives the annotate function to __annotate__ of the class and to that of its __new__. _make_eager_annotate checks each type at once, with the name of the field in the text; its function gives the checked types for VALUE and FORWARDREF, the texts for STRING and a NotImplementedError for any other format. NamedTuple(name, fields): the items are taken one after the other, and the type of each is checked before the next one is taken, so the first exception of the two kinds passes; a later pair with the same name wins, and the class has these fields, no defaults, the module of the caller and __orig_bases__ (NamedTuple,). The class statement: an AssertionError without NamedTuple, a TypeError for __classcell__, then for a base that is not Generic; the fields are the annotations in their order; for a function the FORWARDREF ones are checked at once and what it gives later is checked again unless the format is STRING; the first field without a value after one with a value is a TypeError that names all those before it; the defaults are the values of the last fields; then, in the order of the body, a prohibited name is an AttributeError, a name that is neither special nor a field is assigned, and __set_name__ of the type of each value that has it is called, fields too, with the value, the class and the name, and an exception of it passes with a note that has the class of the value, the name and the name of the class; with Generic the class gets __class_getitem__ and __init_subclass__ is called; the bases are those of the statement with tuple in the place of NamedTuple. The first exception passes everywhere. __mro_entries__ gives one class, and is an AssertionError without NamedTuple. Wrong functions are refuted, also None as each value and a class without __class_getitem__."
    source := "Lib/typing.py:3009-3013, 3016-3027, 3031-3036, 3040-3113, 3116-3140, 3144-3146", status := .proven
    prop := ``NtRow, thm := some ``ntRow_proven, notes := limits ++ " collections.namedtuple, annotationlib, _caller and the call of __init_subclass__ are given by their outcomes. The assignment to the class does not fail." },
  { id := "typing-module-getattr", pyFile := "Lib/typing.py"
    pyFns := ["__getattr__"]
    statement := "For every name: ForwardRef is that of annotationlib; Pattern and Match are aliases of the class of re with this name, with one parameter; ContextManager and AsyncContextManager are aliases of the class of contextlib with Abstract before the name, with two parameters, the second bool | None by default; _collect_parameters warns with this text and is _collect_type_parameters; ByteString warns by warnings._deprecated with these arguments and is an alias of collections.abc.ByteString, whose isinstance and issubclass warn before they answer as another alias does; the exception of a warning passes. Any other name is an AttributeError with its repr. Five wrong functions are refuted."
    source := "Lib/typing.py:3880-3949", status := .proven
    prop := ``LazyRow, thm := some ``lazyRow_proven, notes := "The objects are named by what makes them. What is stored in the globals is typing-module-globals. The imports do not fail." },
  { id := "typing-union-old-name", pyFile := "Lib/typing.py"
    pyFns := ["_UnionGenericAliasMeta.__instancecheck__", "_UnionGenericAliasMeta.__subclasscheck__", "_UnionGenericAliasMeta.__eq__", "_UnionGenericAliasMeta.__hash__", "_UnionGenericAlias.__new__"]
    statement := "Each of these but the hash first calls warnings._deprecated('_UnionGenericAlias', remove=(3, 17)), whose exception passes. Then: isinstance and issubclass are those of Union; == is True for the class itself and for Union and NotImplemented for all else; a call gives Union[parameters]. The hash is that of Union. 13 wrong functions are refuted."
    source := "Lib/typing.py:1716-1719, 1721-1724, 1726-1731, 1733-1734, 1746-1749", status := .proven
    prop := ``UgaRow, thm := some ``ugaRow_proven, notes := limits },
  { id := "typing-alias-attributes", pyFile := "Lib/typing.py"
    pyFns := ["_BaseGenericAlias.__init__", "_GenericAlias.__init__", "_AnnotatedAlias.__init__"]
    statement := "All attributes that the three __init__ assign, with their names, values and order. The base: _inst, _name, __origin__ and __slots__ = None. _GenericAlias: these four, __args__ (the tuple of the arguments, or of the one that is no tuple, with `...` for _TypingEllipsis), __parameters__ as _collect_type_parameters gives them, and, without a name, __module__ of the origin; the exceptions of both pass. _AnnotatedAlias: of an Annotated the type in it is the origin, and its metadata come first; then the attributes of _GenericAlias(origin, origin, name='Annotated') and __metadata__. An alias of the model has the arguments and the parameters that are assigned, and exists exactly if the attributes can be assigned. Wrong functions are refuted, with other parameters, another name, other __args__, and without __slots__ or __module__."
    source := "Lib/typing.py:1271-1275, 1391-1403, 2221-2226", status := .proven
    prop := ``AttrsRow, thm := some ``attrsRow_proven, notes := limits ++ " origin.__module__ is given with the call. The assignments do not fail." },
  { id := "typing-tp-cache-decorator", pyFile := "Lib/typing.py"
    pyFns := ["_tp_cache"]
    statement := "_tp_cache(func, typed=...): without a function the decorator for this typed, and nothing is stored; the decorator then does to a function what the first form does. With a function: the lru_cache of the function with this typed is its item in _caches, its cache_clear is the last item of _cleanups, and the result is inner for this function, with the attributes of the function by functools.wraps. A call of inner goes through the cache of its function as typing-tp-cache says, where typed decides which arguments are one key, also after another function got a cache. Six wrong functions are refuted, also one that ignores typed and one that registers no cleanup."
    source := "Lib/typing.py:395-423", status := .proven
    prop := ``TpCacheRow, thm := some ``tpCacheRow_proven, notes := "functools.lru_cache is described by its rule (up to 128 items, the least recently used one first out). functools.update_wrapper is given by the function whose attributes it copies. The functions are named by numbers." },
  { id := "typing-literal-pairs", pyFile := "Lib/typing.py"
    pyFns := ["_value_and_type_iter"]
    statement := "_value_and_type_iter(parameters): one pair for each argument, in order: the argument and its type. For two equal objects the types are one exactly by the relation that the statements about Literal use. Literal[...] made from these pairs, as the source does, is that of typing-literal, and two such lists of pairs are one set exactly if each argument of one has an equal one of its type in the other. Three wrong functions are refuted: without the type, reversed, and one pair for equal arguments."
    source := "Lib/typing.py:1752-1753", status := .proven
    prop := ``PairsRow, thm := some ``pairsRow_proven, notes := limits ++ " The type of a class is its metaclass, which is one for all classes that are equal." },
  { id := "typing-decorator-results", pyFile := "Lib/typing.py"
    pyFns := ["runtime_checkable", "overload", "get_type_hints"]
    statement := "runtime_checkable(cls): the class itself, after the assignments of typing-protocol-hook, or the exception that is there. overload(func): _overload_dummy for each function, also for one without a __module__, __qualname__ or __code__, and the registry of typing-overload, in which only the module of the function can be new. get_type_hints: format=None is VALUE, and each other format goes on as it is, for a class and for another object; the rest is typing-get-type-hints. Eight wrong functions are refuted: None as the result, no exception, the function itself or None from overload, an overload that registers nothing, None as FORWARDREF or STRING, and a format that is dropped."
    source := "Lib/typing.py:2324-2366, 2396-2514, 2707-2744", status := .proven
    prop := ``BackRow, thm := some ``backRow_proven, notes := limits ++ " The limits of typing-protocol-hook, typing-overload and typing-get-type-hints." },
  { id := "typing-newtype-or", pyFile := "Lib/typing.py"
    pyFns := ["NewType.__or__", "NewType.__ror__"]
    statement := "For every NewType and other object: self | other is Union[self, other], and other | self is Union[other, self], with the operands in this order and as Union makes them: the arguments of a union in its place, each as _type_check gives it, of equal ones the first, and one alone is no union. Four wrong functions for each are refuted: the other order, one operand lost, and no check."
    source := "Lib/typing.py:3531-3532, 3534-3535", status := .proven
    prop := ``NewOrRow, thm := some ``newOrRow_proven, notes := limits ++ " A NewType is an object with its identity as its equality." },
  { id := "typing-module-globals", pyFile := "Lib/typing.py"
    pyFns := ["__getattr__"]
    statement := "__getattr__(attr) of the module, with its globals before and after: the object or the exception of typing-module-getattr; an object is stored in the globals under this name, and an exception leaves them as they were. So after an access that gave an object each further one gives this object, without a warning and without a change. Four wrong functions are refuted: nothing stored, another name, None for an exception, and an item stored after an exception."
    source := "Lib/typing.py:3880-3949", status := .proven
    prop := ``GetGRow, thm := some ``getGRow_proven, notes := "As typing-module-getattr. The lookup of a name in the module before __getattr__ is that of its dict." },
  { id := "typing-subst-law", pyFile := "Lib/typing.py"
    pyFns := ["_GenericAlias.__getitem__", "_GenericAlias._determine_new_args", "_GenericAlias._make_substitution"]
    statement := "Substitution on trees of types that are defined on their own: a class, a TypeVar, *Ts, a ParamSpec, a list of types as the value of a ParamSpec, X[...] and Callable[...]. For each alias with type parameters, at most one of them a TypeVarTuple, and a value for each: X[A] is the alias of the tree in which all type parameters are replaced at the same time; the types for *Ts take its place, and so do those for a ParamSpec in a Callable, while elsewhere they stay one list. __parameters__ are the type parameters of the arguments, each once, in the order of the first appearance. X[A][B] is X[A[B]], where A[B] is A with its type parameters replaced by B. Five wrong substitutions are refuted, also one that replaces one type parameter after the other."
    source := "Lib/typing.py:1421-1450, 1452-1479, 1481-1541", status := .proven
    prop := ``Law.SubstLaw, thm := some ``Law.substLaw_proven, notes := limits ++ " The aliases are _GenericAlias and _CallableGenericAlias; types.GenericAlias, Union, Annotated, Literal, Concatenate, `...` and unpacked tuples are not in these trees. A TypeVarTuple with a default gets at least one type, since with none it has its default. The cache is not in the statement: see typing-cache-order. Also tested directly on CPython: difftest/corelibs_laws.py, typing-subst-law; typing-subst-unproved tests the same with types.GenericAlias, Union and Annotated, which is not proven." },
  { id := "typing-parts-law", pyFile := "Lib/typing.py"
    pyFns := ["get_origin", "get_args", "_GenericAlias.__reduce__", "_CallableGenericAlias.__reduce__"]
    statement := "What a subscript made is taken apart: for a special alias such as List or Dict (also with defaults), for Tuple (also with `...`), for Callable and for a generic class with a value for each type parameter, get_origin gives the origin; the subscript with what get_args gives makes the same alias again, and so does the subscript with what __reduce__ gives. For Callable get_args gives two objects. For a generic class it gives the values in the order of the type parameters, a list for a ParamSpec as a tuple and those for a TypeVarTuple in its place. Three wrong statements are refuted, also that __args__ of a Callable could be used in this way."
    source := "Lib/typing.py:1558-1566, 1661-1665, 2556-2583, 2586-2609", status := .proven
    prop := ``Law.PartsLaw, thm := some ``Law.partsLaw_proven, notes := limits ++ " The same alias: the class, the origin, the arguments, the name and _inst are one. The types of the parameters of a Callable are no tuples and no lists. For a generic class the values are those of typing-subst-law. Union, Literal, Annotated and types.GenericAlias are not in the statement. Also tested directly on CPython: difftest/corelibs_laws.py, typing-parts-law; typing-parts-unproved tests other aliases, and the hash and the text, which is not proven." },
  { id := "typing-sets-law", pyFile := "Lib/typing.py"
    pyFns := ["Optional", "Literal", "_LiteralGenericAlias.__eq__", "_LiteralGenericAlias.__hash__"]
    statement := "Two unions, or what Union gives for one member, are equal exactly if each member of one is equal to a member of the other, where a union among the arguments counts as its members. Two Literals, where a Literal among the arguments counts as its values, can be compared, and are equal exactly if they have the same values with the same types, so that 1, True and 1.0 are three; equal ones have one hash, for each hash of sets. Optional[X] is Union[X, None]. Three wrong rules are refuted: with the order, and without the types."
    source := "Lib/typing.py:760-763, 767-800, 1757-1761, 1763-1764", status := .proven
    prop := ``Law.SetsLaw, thm := some ``Law.setsLaw_proven, notes := limits ++ " Each member and value has a hash. The class _TypingEllipsis is no value of a Literal here. The hash of a union, that of a frozenset in C, is not in the statement. Also tested directly on CPython: difftest/corelibs_laws.py, typing-sets-law." },
  { id := "typing-annotated-law", pyFile := "Lib/typing.py"
    pyFns := ["Annotated"]
    statement := "Annotated[Annotated[t, x...], y...] is Annotated[t, x..., y...], for every t that Annotated takes and at least one y."
    source := "Lib/typing.py:2264-2321", status := .proven
    prop := ``AnnotatedFlat, thm := some ``annotatedFlat, notes := limits ++ " t is no Generic[...] or Protocol[...]. Also tested directly on CPython: difftest/corelibs_laws.py, typing-annotated-law; typing-strip-unproved tests that _strip_annotations gives the type without Annotated, which is not proven." },
  { id := "typing-prepare-law", pyFile := "Lib/typing.py"
    pyFns := ["_typevartuple_prepare_subst"]
    statement := "If _typevartuple_prepare_subst gives a result, this has one argument for each parameter exactly if no argument is an unpacked tuple of any length, or no parameter or no argument is before that tuple, or at least as many arguments come after it as there are parameters after the TypeVarTuple. So the class of typing-prepare-count-part is the largest one."
    source := "Lib/typing.py:1090-1128", status := .proven
    prop := ``Law.PrepLargest, thm := some ``Law.prepLargest_proven, notes := limits ++ " Also tested directly on CPython: difftest/corelibs_laws.py, typing-prepare-law." },
  { id := "typing-hints-law", pyFile := "Lib/typing.py"
    pyFns := ["get_type_hints"]
    statement := "get_type_hints of a class, for annotations that can be read and evaluated: the names are in the order of their first appearance from the last class of the MRO to the first; the value of a name is that of the first class of the MRO that has it, as for an attribute; with include_extras this dict is the result, and without it the dict in which each value went through _strip_annotations. Four wrong functions are refuted: a base wins, the bases are not looked at, and an include_extras that is always or never true."
    source := "Lib/typing.py:2434-2464", status := .proven
    prop := ``Law.HintsLaw, thm := some ``Law.hintsLaw_proven, notes := limits ++ " The format is not STRING. The value of an annotation in its class is that of typing-get-type-hints. Also tested directly on CPython: difftest/corelibs_laws.py, typing-hints-law." },
  { id := "typing-overload-law", pyFile := "Lib/typing.py"
    pyFns := ["overload", "get_overloads", "clear_overloads"]
    statement := "After clear_overloads() and @overload of any functions, get_overloads(f) gives those with the module and the qualified name of f, in the order in which they were decorated, if no two of them begin at one line; and after clear_overloads() it gives none. A function without __module__, __qualname__ or __code__ is not among them. Four wrong functions are refuted: the reverse order, one lost, nothing registered, and functions of another name."
    source := "Lib/typing.py:2707-2744, 2747-2756, 2759-2761", status := .proven
    prop := ``Law.OverloadLaw, thm := some ``Law.overloadLaw_proven, notes := "f has a module and a qualified name. For two functions at one line the second takes the place of the first: typing-overload. Also tested directly on CPython: difftest/corelibs_laws.py, typing-overload-law." }
]
end PyLean.CoreLibs.TypingMod
