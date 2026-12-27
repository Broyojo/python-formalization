import PyLean.Registry
import PyLean.CoreLibs.InspectMod.Rows
import PyLean.CoreLibs.InspectMod.Closure
import PyLean.CoreLibs.InspectMod.Partial
import PyLean.CoreLibs.InspectMod.FromReg
import PyLean.CoreLibs.InspectMod.WholeReg
import PyLean.CoreLibs.InspectMod.TreeFmtReg
import PyLean.CoreLibs.InspectMod.FilesReg
import PyLean.CoreLibs.InspectMod.DocsReg
import PyLean.CoreLibs.InspectMod.TextReg
import PyLean.CoreLibs.InspectMod.ObjReg
import PyLean.CoreLibs.InspectMod.DeriveReg
import PyLean.CoreLibs.InspectMod.ModuleReg
import PyLean.CoreLibs.InspectMod.Classify
import PyLean.CoreLibs.InspectMod.FromStrReg
import PyLean.CoreLibs.InspectMod.PartialLaw
import PyLean.CoreLibs.InspectMod.TextLaw

/-! Lib/inspect.py. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean.Registry

/-- What the entries on signatures take for granted. -/
def limits : String := "The objects of the user (defaults, annotations, arguments) are any functions of a state outside: their __eq__, __bool__, __hash__, __repr__ may raise, answer differently each time, and give any object. Limits: an object equals another in Lean if it is the same one; what they do does not change the signature that is being read; the parameters in a signature are finished Parameter objects, whose slots are all set, and the mapping of a signature has the names of its parameters as keys; names are strs and not of a subclass of str with methods of its own; subclasses of Parameter, Signature and BoundArguments with their own __init__ or methods are not modelled, and the text of an AttributeError for a slot that is not set is that for the class itself; __cause__ is not modelled. "
def askLimits : String := "Limits: an object is what it answers: each question (isinstance, an attribute, bool, repr, a call) may raise, answer differently the next time and give any object, and a statement holds for all of them. What type(o), callable(o) and `is` say does not change. MemoryError and recursion are not modelled. "
def entries : List PyLean.Registry.Entry := [
  { id := "inspect-parameter-kind", pyFile := "Lib/inspect.py"
    pyFns := ["_ParameterKind.__new__", "_ParameterKind.__str__"]
    statement := "__new__ gives a member with the number of members before it as its int and its _value_, and the text of the class body as its description, so the five kinds are 0 to 4 with their descriptions, in the order of the source. __str__ is the name of the member. The bodies are short and constant for each member. Wrong ones are refuted: numbers from 1; the description as the value; the description as the text."
    source := "Lib/inspect.py:2640-2655", status := .proven
    prop := ``KindRow, thm := some ``kindRow_proven, notes := limits },
  { id := "inspect-parameter-init", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.__init__"]
    statement := "The kind is looked up first, and stored; a ValueError of the enum becomes 'value ... is not a valid Parameter.kind' with the repr of the object, and other exceptions pass. A default for *args or **kwargs is a ValueError, before default and annotation are stored. A name that is missing is a ValueError and one that is no str a TypeError. '.0' and the like, as a comprehension names its argument, need the kind POSITIONAL_OR_KEYWORD and become 'implicit0', positional-only; '.format' becomes 'format'; then a name that is no identifier, or a keyword and not positional-only, is a ValueError. The empty str is an IndexError. No other function has this outcome, with the slots that are set after an exception, for every state and every outside. Eight wrong ones are refuted, such as: the name checked before the kind; a default for *args passes; a keyword passes; '.0' is refused; an empty name is a ValueError."
    source := "Lib/inspect.py:2697-2742", status := .proven
    prop := ``ParamInitRow, thm := some ``paramInitRow_proven, notes := limits },
  { id := "inspect-parameter-getters", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.name", "Parameter.default", "Parameter.annotation", "Parameter.kind"]
    statement := "Each gives its slot; a slot that is not set is an AttributeError with the name of the slot. Nothing else is asked, and nothing changes. The bodies return one field. Wrong ones are refuted for each: another slot, or a value where the slot is not set."
    source := "Lib/inspect.py:2754-2768", status := .proven
    prop := ``ParamGetRow, thm := some ``paramGetRow_proven, notes := limits },
  { id := "inspect-parameter-pickle", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.__reduce__", "Parameter.__setstate__"]
    statement := "__reduce__ gives the name and the kind as arguments of the class, and default and annotation as the state. __setstate__ stores the default and then the annotation, each at once; a key that is missing is a KeyError, and other keys are not looked at. No other function has these outcomes. Law: the state of a finished parameter, set on an object with its name and kind, gives an object with the same four slots. At least three wrong functions are refuted for each."
    source := "Lib/inspect.py:2744-2752", status := .proven
    prop := ``ParamPickleRow, thm := some ``paramPickleRow_proven, notes := limits },
  { id := "inspect-parameter-replace", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.replace"]
    statement := "What is not given is taken from the slots, in the order name, kind, annotation, default; then the constructor runs on a new object, with all its checks. No other function has this outcome. Law: replace() without arguments gives an object with the same four slots, for a name that is an identifier and no keyword, or positional-only, and without a default for *args and **kwargs. At least three wrong functions are refuted, such as: the values of the object win; the constructor's checks are left out."
    source := "Lib/inspect.py:2770-2786", status := .proven
    prop := ``ParamReplaceRow, thm := some ``paramReplaceRow_proven, notes := limits },
  { id := "inspect-parameter-text", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter._format", "Parameter.__str__", "Parameter.__repr__"]
    statement := "_format gives 'name', 'name: annotation', 'name=default' or 'name: annotation = default', with * before *args and ** before **kwargs; the annotation is formatted before the repr of the default is asked for, and the flag of quotes goes to formatannotation. __str__ is that with quotes, and __repr__ puts it between '<Class \"' and '\">'. No other functions have these outcomes. At least three wrong ones are refuted for each, such as: no spaces around = after an annotation; the stars lost; the class always Parameter."
    source := "Lib/inspect.py:2788-2817", status := .proven
    prop := ``ParamTextRow, thm := some ``paramTextRow_proven, notes := limits ++ "formatannotation is outside." },
  { id := "inspect-parameter-hash", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.__hash__"]
    statement := "The hash of the tuple of name, kind, annotation and default; the annotation is hashed before the default, and an exception of either passes. No other function has this outcome. Three wrong ones are refuted: the default left out; the default hashed first; a value that cannot be hashed passed over."
    source := "Lib/inspect.py:2819-2820", status := .proven
    prop := ``ParamHashRow, thm := some ``paramHashRow_proven, notes := limits },
  { id := "inspect-parameter-eq", pyFile := "Lib/inspect.py"
    pyFns := ["Parameter.__eq__"]
    statement := "True for the object itself, and NotImplemented for what is no Parameter. False if the names or the kinds differ, and then nothing else is asked. Else what the comparison of the defaults gives, as it is, if that is false; and else what the comparison of the annotations gives, whatever object it is. No other function has this outcome. Five wrong ones are refuted, such as: always a bool; the annotations not compared; the defaults compared although the names differ."
    source := "Lib/inspect.py:2822-2830", status := .proven
    prop := ``ParamEqRow, thm := some ``paramEqRow_proven, notes := limits },
  { id := "inspect-signature-init", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.__init__"]
    statement := "Without parameters the signature has none. With validation the first parameter that breaks a rule is a ValueError, also if the iterable would raise later. The rules, in this order: a second *args or **kwargs; a kind that belongs before one that is there; a positional parameter without default after one with a default; a name twice. If none breaks one, the exception of the iterable passes, or the parameters are stored in their order. Without validation nothing is checked, and of two parameters with one name the last takes the place of the first. An object keeps its slots if there is an exception. No other function has this outcome. Law: parameters that pass are what a call can work with (kinds in order, at most one *args and **kwargs, no name twice). Five wrong functions are refuted, such as: a name twice passes; the exception of the iterable comes first; the return annotation lost."
    source := "Lib/inspect.py:2993-3051", status := .proven
    prop := ``SigInitRow, thm := some ``sigInitRow_proven, notes := limits },
  { id := "inspect-signature-slots", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.parameters", "Signature.return_annotation", "Signature.__reduce__", "Signature.__setstate__"]
    statement := "parameters and return_annotation give their slots, or the AttributeError with the name of the slot. __reduce__ gives the parameters, in order, as the argument of the class, and the return annotation as the state; __setstate__ stores it, and a missing key is a KeyError. No other functions have these outcomes. Law: the state of a signature, set on an object with its parameters, gives the same slots. Wrong functions are refuted: one for each getter, which returns one field, and three for each other method."
    source := "Lib/inspect.py:3063-3069 and 3265-3271", status := .proven
    prop := ``SigSlotRow, thm := some ``sigSlotRow_proven, notes := limits },
  { id := "inspect-signature-replace", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.replace"]
    statement := "What is not given is taken from the object, the parameters first; then the constructor makes a new object, with validation. None for parameters gives a signature without parameters. No other function has this outcome. Three wrong ones are refuted: None keeps the parameters; the new parameters are not checked; the annotation of the object is lost."
    source := "Lib/inspect.py:3071-3084", status := .proven
    prop := ``SigReplaceRow, thm := some ``sigReplaceRow_proven, notes := limits },
  { id := "inspect-signature-eq", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.__eq__", "Signature._hash_basis"]
    statement := "True for the object itself, and NotImplemented for what is no Signature. Else a bool: first the parameters that are not keyword-only, one pair after the other in their order, before the numbers of them are compared; then the keyword-only ones by name, in any order, if there are as many; then the return annotations. The same object is equal without a question, and the first difference ends the comparison. No other function has this outcome. Four wrong ones are refuted, such as: the order of keyword-only parameters counts; the return annotation does not."
    source := "Lib/inspect.py:3088-3095 and 3102-3107", status := .proven
    prop := ``SigEqRow, thm := some ``sigEqRow_proven, notes := limits },
  { id := "inspect-signature-hash", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.__hash__", "Signature._hash_basis"]
    statement := "The hash of the tuple of three: the tuple of the parameters that are not keyword-only, the frozenset of those that are, and the return annotation. The keyword-only ones are hashed first, in their order, and any exception passes. No other function has this outcome. Three wrong ones are refuted: the order of keyword-only parameters counts; the return annotation left out; what cannot be hashed passed over."
    source := "Lib/inspect.py:3088-3100", status := .proven
    prop := ``SigHashRow, thm := some ``sigHashRow_proven, notes := limits ++ "The frozenset holds the parameters whose hashes are given; that two equal ones count once is part of the function setHash." },
  { id := "inspect-signature-format", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.format"]
    statement := "The texts of the parameters in their order, with '/' after the last positional-only one and '*' before the first keyword-only one if no *args is before it, in parentheses with ', ' between them. If that is longer than max_width, each part has a line of its own, with four spaces before it. The width does not count the return annotation, which follows after ' -> '. No other function has this outcome. Six wrong ones are refuted, such as: no '/'; the width not used; a list as long as the width broken. The difftest also makes a function with `def` from the text of each valid signature and finds the same parameters."
    source := "Lib/inspect.py:3279-3337", status := .proven
    prop := ``SigFormatRow, thm := some ``sigFormatRow_proven, notes := limits ++ "formatannotation is outside." },
  { id := "inspect-signature-text", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.__str__", "Signature.__repr__"]
    statement := "__str__ is format() without a width and with quotes around annotations that are strs; __repr__ puts it between '<Class ' and '>'. No other functions have these outcomes. Three wrong ones are refuted for each."
    source := "Lib/inspect.py:3273-3277", status := .proven
    prop := ``SigTextRow, thm := some ``sigTextRow_proven, notes := limits },
  { id := "inspect-bind", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind"]
    statement := "The exact outcome for every signature and call, with the text of every TypeError. The positional parameters in front take one positional argument each; if a keyword names one of them that is not positional-only, the first such is 'multiple values for argument'. Arguments left over need a *args at that place, else 'too many positional arguments'. If none are left over, positional-only parameters with a default that a keyword names are passed over; the next parameter is an error if it is positional-only and named, or, for bind, if it lacks a value. After that each plain parameter takes the keyword of its name, also a positional-only one, one without a value is an error for bind, and keywords left over go to **kwargs or are an error. Six wrong functions are refuted, such as: the keyword wins; keywords that reach nothing are dropped; the defaults are among the arguments."
    source := "Lib/inspect.py:3109-3249", status := .proven
    prop := ``BindRow, thm := some ``bindRow_proven, notes := limits ++ "kwargs has strs as keys, no key twice, as a call gives it." },
  { id := "inspect-bind-methods", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.bind", "Signature.bind_partial"]
    statement := "bind is _bind with every parameter needing a value, and bind_partial is _bind without that; both with the outcome of the entry inspect-bind. Three wrong functions are refuted for each: the other one; the keywords lost; too many arguments, or every error, passed over."
    source := "Lib/inspect.py:3251-3263", status := .proven
    prop := ``Bind1Row, thm := some ``bind1Row_proven, notes := limits },
  { id := "inspect-bind-law", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind", "Signature.bind", "Signature.bind_partial", "BoundArguments.args", "BoundArguments.kwargs", "BoundArguments.apply_defaults"]
    statement := "The rule of a call, stated by itself after the reference manual (what each parameter gets from the arguments, from left to right), agrees with binding: bind takes exactly the calls that the function takes, and gives each parameter the value that the call gives it; bind_partial does so with parameters left open. Hypotheses: the signature is one that the constructor lets pass, no keyword comes twice, and no keyword has the name of an omitted positional-only parameter behind another omitted one, or, for bind_partial, of one without a default; without the last one it is false (inspect-bind-takes-calls, inspect-bind-partial-takes). Law: f(*ba.args, **ba.kwargs) is the same call again, with every value from the same place; after apply_defaults the arguments are the values that the body sees, and they make a call with these values. The rule of the call is tested against real functions."
    source := "Lib/inspect.py:3109-3249, 2860-2939; Doc/reference/expressions.rst, Calls", status := .proven
    prop := ``BindLaw, thm := some ``bindLaw_proven, notes := limits },
  { id := "inspect-bind-takes-calls", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind", "Signature.bind"]
    statement := "bind takes exactly the calls that the function takes, for every signature and call. False: for def f(a=1, b=2, /), bind(b=3) gives b the value 3, and f(b=3) is a TypeError. With **kwargs the call is good, but b=3 goes into kwargs and b keeps its default."
    source := "Lib/inspect.py:3138-3155 and 3202-3230", status := .refuted
    prop := ``BindTakesCalls, thm := some ``bindTakesCalls_refuted, notes := limits, bug := some "corelibs-inspect-bind-positional-only" },
  { id := "inspect-bind-partial-takes", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind", "Signature.bind_partial"]
    statement := "bind_partial takes what later positional arguments can complete to a call. False: for def f(a, /, **kw) the call f(5, a=1) is good, but bind_partial(a=1) is a TypeError, so signature(partial(f, a=1)) is a ValueError."
    source := "Lib/inspect.py:3138-3142", status := .refuted
    prop := ``BindPartialTakes, thm := some ``bindPartialTakes_refuted, notes := limits, bug := some "corelibs-inspect-bind-partial-keyword" },
  { id := "inspect-bound-kwargs-tuple", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.kwargs", "BoundArguments.apply_defaults"]
    statement := "The keywords of the result of bind_partial never have the name of *args, which no keyword can reach. False after apply_defaults: for def f(a, *b), bind_partial() gives the kwargs {'b': ()}."
    source := "Lib/inspect.py:2896-2911 and 2930-2931", status := .refuted
    prop := ``KwargsNoTuple, thm := some ``kwargsNoTuple_refuted, notes := limits, bug := some "corelibs-inspect-bound-kwargs-tuple" },
  { id := "inspect-bound-args", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.args", "BoundArguments.kwargs"]
    statement := "args are the values of the positional parameters and *args, whose tuple is given item by item, up to the first one without a value. kwargs has the values of all parameters from there on, by name, in the order of the signature, the tuple of *args too, and the dict of **kwargs item by item; what has no value is left out. No other functions have these outcomes. Three wrong ones are refuted for each, such as: values after a gap are positional; what is in args is in kwargs too."
    source := "Lib/inspect.py:2860-2911", status := .proven
    prop := ``BArgsRow, thm := some ``bArgsRow_proven, notes := limits ++ "arguments has a tuple for *args and a dict with str keys for **kwargs, as binding makes them." },
  { id := "inspect-bound-defaults", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.apply_defaults"]
    statement := "The new arguments have, in the order of the signature, each parameter with a value: what it has, else its default, else () for *args and {} for **kwargs. A plain parameter with neither is left out, and so is every name that is no parameter. No other function has this outcome. Four wrong ones are refuted, such as: the new values at the end; no empty tuple and dict."
    source := "Lib/inspect.py:2913-2939", status := .proven
    prop := ``BDefaultsRow, thm := some ``bDefaultsRow_proven, notes := limits },
  { id := "inspect-bound-slots", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.__init__", "BoundArguments.signature", "BoundArguments.__getstate__", "BoundArguments.__setstate__"]
    statement := "__init__ stores both objects as they are. signature gives its slot, or an AttributeError. __getstate__ is the dict of both, the signature first; __setstate__ stores them in this order, and a missing key is a KeyError after what was stored before. No other functions have these outcomes. Wrong ones are refuted: one for __init__ and for signature, whose bodies store or return fields, and three for each other method."
    source := "Lib/inspect.py:2852-2858 and 2949-2954", status := .proven
    prop := ``BSlotRow, thm := some ``bSlotRow_proven, notes := limits },
  { id := "inspect-bound-eq-repr", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.__eq__", "BoundArguments.__repr__"]
    statement := "__eq__ is True for the object itself, and NotImplemented for what is no BoundArguments; else the signatures are compared, and only if they are equal the arguments, as dicts, in which the order does not count. __repr__ is '<Class (name=value, ...)>' with the repr of each value, in order. No other functions have these outcomes. Four and three wrong ones are refuted, such as: the arguments compared although the signatures differ; the order counts; an exception of a repr passed over."
    source := "Lib/inspect.py:2941-2947 and 2956-2960", status := .proven
    prop := ``BEqRow, thm := some ``bEqRow_proven, notes := limits },
  { id := "inspect-isinstance", pyFile := "Lib/inspect.py"
    pyFns := ["ismodule", "isclass", "ismethod", "ismemberdescriptor", "isgetsetdescriptor", "isfunction", "isasyncgen", "isgenerator", "iscoroutine", "istraceback", "isframe", "iscode", "isbuiltin", "ismethodwrapper"]
    statement := "Each is isinstance(object, C) as it is, for its own class C of the module types (isclass: type), and nothing else is asked; an exception of isinstance passes. The bodies are one call. For each class, no function that asks for another class has this outcome; wrong too are the negation, and False for an exception."
    source := "Lib/inspect.py:182, 186, 190, 245, 262, 288, 348, 367, 371, 388, 406, 436, 446, 450", status := .proven
    prop := ``IsARow, thm := some ``isARow_proven, notes := askLimits ++ "The class of each of the fourteen functions is tested on the interpreter." },
  { id := "inspect-isinstance-never", pyFile := "Lib/inspect.py"
    pyFns := ["ismemberdescriptor", "isgetsetdescriptor"]
    statement := "The versions for an interpreter without these types are the constant False: no object is looked at, and nothing changes. The bodies are constant. Wrong: True; the test of the other version."
    source := "Lib/inspect.py:253 and 270", status := .proven
    prop := ``NeverRow, thm := some ``neverRow_proven, notes := askLimits ++ "CPython has both types, so these two bodies cannot be run there, and are checked by reading." },
  { id := "inspect-ispackage", pyFile := "Lib/inspect.py"
    pyFns := ["ispackage"]
    statement := "True exactly for a module that has the attribute __path__; the attribute is read only for a module, and only an AttributeError means that there is none. No other function has this outcome. Three wrong ones are refuted: any module; any object with __path__; the attribute first."
    source := "Lib/inspect.py:194", status := .proven
    prop := ``PackageRow, thm := some ``packageRow_proven, notes := askLimits },
  { id := "inspect-descriptors", pyFile := "Lib/inspect.py"
    pyFns := ["ismethoddescriptor", "isdatadescriptor"]
    statement := "Both are False for a class, a method and a function, whose types are not looked at further. Else ismethoddescriptor is True if the type has __get__ and neither __set__ nor __delete__, and isdatadescriptor if the type has __set__ or __delete__; the questions come in this order and stop when the answer is known. No other functions have these outcomes. Three wrong ones are refuted for each, such as: without a look at __delete__; __get__ is asked of a function."
    source := "Lib/inspect.py:211-217 and 232-236", status := .proven
    prop := ``DescrRow, thm := some ``descrRow_proven, notes := askLimits },
  { id := "inspect-descriptor-law", pyFile := "Lib/inspect.py"
    pyFns := ["ismethoddescriptor", "isdatadescriptor", "isroutine"]
    statement := "For an object whose answers do not change and that raises nothing: never are ismethoddescriptor and isdatadescriptor both true; and what is a method descriptor is a routine."
    source := "Lib/inspect.py:196-236 and 452-459", status := .proven
    prop := ``DescrLaw, thm := some ``descrLaw_proven, notes := askLimits },
  { id := "inspect-isroutine", pyFile := "Lib/inspect.py"
    pyFns := ["isroutine"]
    statement := "The first of six tests that is true ends it with True: a builtin, a function, a method, a method descriptor in the sense of ismethoddescriptor, a method wrapper, the object that a singledispatchmethod gives; else False. No other function has this outcome. Three wrong ones are refuted, such as: without the method descriptors."
    source := "Lib/inspect.py:454-459", status := .proven
    prop := ``RoutineRow, thm := some ``routineRow_proven, notes := askLimits },
  { id := "inspect-isawaitable", pyFile := "Lib/inspect.py"
    pyFns := ["isawaitable"]
    statement := "True for a coroutine; for a generator whose code has the flag of types.coroutine; and for an Awaitable. A generator without the flag is asked the third question too, and gi_code and co_flags are read of a generator only. No other function has this outcome. Three wrong ones are refuted, such as: every generator."
    source := "Lib/inspect.py:375-378", status := .proven
    prop := ``AwaitableRow, thm := some ``awaitableRow_proven, notes := askLimits },
  { id := "inspect-isabstract", pyFile := "Lib/inspect.py"
    pyFns := ["isabstract"]
    statement := "False for what is no class. True with the flag TPFLAGS_IS_ABSTRACT. False if the metaclass is no ABCMeta, or if the class has __abstractmethods__ already. Else, for a class that is still being made: whether a value in its dict has a true __isabstractmethod__, or its own value for a name in the __abstractmethods__ of a base has. The first such value ends the search. No other function has this outcome. Three wrong ones are refuted, such as: only the flag; without the bases."
    source := "Lib/inspect.py:463-483", status := .proven
    prop := ``AbstractRow, thm := some ``abstractRow_proven, notes := askLimits ++ "The items of the dict and of an iterable are read at once." },
  { id := "inspect-signature-tests", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_is_builtin", "_signature_is_functionlike"]
    statement := "_signature_is_builtin: a builtin, a method descriptor, an object of one of the four classes of callables that no user defines, or type or object itself. _signature_is_functionlike: False for a class and for what cannot be called, without a look at the attributes; else all four attributes are read, and __code__ must be a code object, __name__ a str, __defaults__ None or a tuple, __kwdefaults__ None or a dict, and none of the last two may be missing. No other functions have these outcomes. Three wrong ones are refuted for each."
    source := "Lib/inspect.py:2077-2084 and 2094-2107", status := .proven
    prop := ``SigTestRow, thm := some ``sigTestRow_proven, notes := askLimits },
  { id := "inspect-code-flag", pyFile := "Lib/inspect.py"
    pyFns := ["_has_code_flag", "isgeneratorfunction", "isasyncgenfunction"]
    statement := "The function of a partialmethod is taken, then that of a method, again and again, then that of a partial object. If this is a function, or like one, the answer is the flag in its co_flags; else False. isgeneratorfunction asks for CO_GENERATOR and isasyncgenfunction for CO_ASYNC_GENERATOR. No other functions have these outcomes. Four and twice three wrong ones are refuted, such as: only for real functions; partial objects are not unwrapped; the flag of the other."
    source := "Lib/inspect.py:295-303, 310 and 344", status := .proven
    prop := ``CodeFlagRow, thm := some ``codeFlagRow_proven, notes := askLimits ++ "The two helpers of functools are questions here. The loop over methods has a bound n in the model, which no finite chain reaches if n is large; a method that is its own __func__ would loop for ever in Python." },
  { id := "inspect-coroutine-mark", pyFile := "Lib/inspect.py"
    pyFns := ["_has_coroutine_mark", "iscoroutinefunction", "markcoroutinefunction"]
    statement := "_has_coroutine_mark: the function of a method, then that of a partial object, has the very mark of the module as its _is_coroutine_marker. iscoroutinefunction: the flag CO_COROUTINE as in _has_code_flag, or else the mark. markcoroutinefunction stores the mark on func.__func__, if there is one, which is read twice, and else on func, and gives back the object with the mark. No other functions have these outcomes. Three wrong ones are refuted for each, such as: any true mark; the method is given back."
    source := "Lib/inspect.py:315-319, 325-328 and 336", status := .proven
    prop := ``CoroMarkRow, thm := some ``coroMarkRow_proven, notes := askLimits ++ "The loop over methods has a bound n in the model." },
  { id := "inspect-attributes", pyFile := "Lib/inspect.py"
    pyFns := ["getmro", "getlineno", "getgeneratorstate", "getcoroutinestate", "getasyncgenstate"]
    statement := "Each is one attribute of the object, read once: __mro__, f_lineno, gi_state, cr_state, ag_state; an exception passes. The bodies are one read. No other functions have these outcomes. Wrong ones are refuted, such as: another attribute; a default for one that is missing."
    source := "Lib/inspect.py:666, 1647, 1825, 1861 and 1894", status := .proven
    prop := ``AttrRow, thm := some ``attrRow_proven, notes := askLimits ++ "That the interpreter gives gi_state and the others one of the four documented texts is not stated here." },
  { id := "inspect-locals", pyFile := "Lib/inspect.py"
    pyFns := ["getgeneratorlocals", "getcoroutinelocals", "getasyncgenlocals"]
    statement := "What is no generator, or no async generator, is a TypeError with its repr. If the frame is None or missing, the result is a new empty dict, else the f_locals of the frame, for which the attribute with the frame is read a second time. getcoroutinelocals does not test the class, and reads the frame once. No other functions have these outcomes. Wrong ones are refuted, such as: {} for what is no generator; the frame read once."
    source := "Lib/inspect.py:1835-1842, 1870-1874 and 1905-1912", status := .proven
    prop := ``LocalsRow, thm := some ``localsRow_proven, notes := askLimits },
  { id := "inspect-descriptor-get", pyFile := "Lib/inspect.py"
    pyFns := ["_descriptor_get"]
    statement := "A class is given back, and so is an object whose type has no __get__; else the result is that of __get__, taken from the type, for the descriptor, the object and the type of the object. No other function has this outcome. Three wrong ones are refuted, such as: classes are bound too."
    source := "Lib/inspect.py:2421-2426", status := .proven
    prop := ``DescrGetRow, thm := some ``descrGetRow_proven, notes := askLimits },
  { id := "inspect-unwrap", pyFile := "Lib/inspect.py"
    pyFns := ["unwrap"]
    statement := "The chain of __wrapped__ is followed up to the first object that is a class, or has no __wrapped__, or for which stop is true; stop is asked only for an object with __wrapped__, which is then read a second time. An object that was met before, or more of them than the limit of recursion, is a ValueError with the repr of the first object. No other function has this outcome. Wrong ones are refuted, such as: one step; stop not asked; the repr of the last object."
    source := "Lib/inspect.py:686-699", status := .proven
    prop := ``UnwrapRow, thm := some ``unwrapRow_proven, notes := askLimits ++ "That id() tells living objects apart is assumed." },
  { id := "inspect-records", pyFile := "Lib/inspect.py"
    pyFns := ["Traceback.__new__", "Traceback.__repr__", "FrameInfo.__new__", "FrameInfo.__repr__"]
    statement := "The fields are stored as they are, and positions is None if it is not given. The repr has the name of the class, and each field with its name and its repr, in order, positions last. No other functions have these outcomes. For __new__, whose body only stores, one wrong function is refuted, and three for each __repr__."
    source := "Lib/inspect.py:1581-1583, 1586-1589, 1652-1654 and 1657-1660", status := .proven
    prop := ``RecordRow, thm := some ``recordRow_proven, notes := askLimits },
  { id := "inspect-frameinfo", pyFile := "Lib/inspect.py"
    pyFns := ["_get_code_position_from_tb", "_get_code_position", "getframeinfo"]
    statement := "_get_code_position: four times None before the first instruction, else the item instruction // 2 of co_positions(), and a StopIteration past the end. getframeinfo: the positions and the frame of a traceback, or of the frame itself; the line is that of the positions, or that of the traceback or frame if there is none; what is no frame then is a TypeError with its repr. The file is asked first, then, for a context above 0, the source, where an OSError means no lines and no index. A frame without a line number is a TypeError of the subtraction then. No other functions have these outcomes. Three wrong ones are refuted for each helper and six for getframeinfo."
    source := "Lib/inspect.py:1592-1600 and 1610-1643", status := .proven
    prop := ``FrameInfoRow, thm := some ``frameInfoRow_proven, notes := askLimits ++ "What getsourcefile, getfile and findsource do is a question here, and getsourcefile(frame) or getfile(frame) is one question. Numbers are ints, and lines a list of str." },
  { id := "inspect-frameinfo-window", pyFile := "Lib/inspect.py"
    pyFns := ["getframeinfo"]
    statement := "For a line that is in the source, of l lines, and a context c above 0, the lines of context are the only part of the source that has min(c, l) lines and has this line at the given index, where the index is c // 2, or less at the start of the source, or more at its end. Three wrong windows are refuted."
    source := "Lib/inspect.py:1630-1638", status := .proven
    prop := ``WindowLaw, thm := some ``windowLaw_proven, notes := askLimits },
  { id := "inspect-frame-lists", pyFile := "Lib/inspect.py"
    pyFns := ["getouterframes", "getinnerframes", "currentframe", "stack", "trace"]
    statement := "getouterframes follows f_back, and getinnerframes tb_next, until the object is false, with one FrameInfo for each: the frame, or tb_frame, and the record of getframeinfo, which is made before the next object is read. currentframe is the frame of the caller, or None without sys._getframe. stack is getouterframes of the frame of the caller; trace is getinnerframes of the traceback of the current exception, or of None. No other functions have these outcomes. Wrong ones are refuted, such as: only the first record; along f_back for a traceback; the exception instead of its traceback."
    source := "Lib/inspect.py:1667-1673, 1680-1686, 1690, 1694 and 1698-1700", status := .proven
    prop := ``FramesRow, thm := some ``framesRow_proven, notes := askLimits ++ "The loop has a bound n in the model; the interpreter makes no cycles. That sys._getframe(1) is the caller is taken from the interpreter." },
  { id := "inspect-getargs", pyFile := "Lib/inspect.py"
    pyFns := ["getargs"]
    statement := "If the names of a code object are the positional ones, the keyword-only ones, *args and **kwargs if its flags have them, and more, the result is the first two together, and the names of the others or None. For what is no code object, a TypeError with its repr. No other functions have these outcomes on a code object that has all its names. Three wrong ones are refuted for each case."
    source := "Lib/inspect.py:1242-1259", status := .proven
    prop := ``GetArgsRow, thm := some ``getArgsRow_proven, notes := askLimits ++ "A code object with fewer names than it counts, which the interpreter never makes, is in the model and in the test, but not in this statement." },
  { id := "inspect-callargs-errors", pyFile := "Lib/inspect.py"
    pyFns := ["_missing_arguments", "_too_many"]
    statement := "_missing_arguments: a TypeError with the number of names without a value, the kind, and their reprs as a list with and before the last. _too_many: a TypeError with how many are taken (a number, from n to m with defaults, at least n with *args) and how many were given, with the keyword-only ones that have a value counted apart; singular and plural are right in each place. No other functions have these outcomes. Four wrong ones are refuted for each."
    source := "Lib/inspect.py:1422-1435 and 1438-1456", status := .proven
    prop := ``CallErrRow, thm := some ``callErrRow_proven, notes := askLimits ++ "For _missing_arguments without a missing name, which getcallargs never asks, the model has an IndexError." },
  { id := "inspect-getcallargs", pyFile := "Lib/inspect.py"
    pyFns := ["getcallargs"]
    statement := "First getfullargspec(func), with its TypeError; then func.__name__, whose exception passes; then, if func is a method and its __self__ is not None, this object is read again and goes in front of the positional arguments. After that, for every FullArgSpec that a function can have: the first keyword, in the order of the call, that reaches nothing or whose parameter has a positional argument is the TypeError; then too many positional arguments; then all positional parameters without a value, and then all keyword-only ones, each in one text. Else the dict has the positional arguments, *args, **kwargs, the keywords, the defaults of positional and those of keyword-only parameters, in this order. No other function has this outcome. Four wrong ones are refuted for the first part, such as: the object of a method is forgotten; the name is read before the function is looked at; and five for the second, such as: the defaults left out."
    source := "Lib/inspect.py:1464-1516", status := .proven
    prop := ``WholeCallRow, thm := some ``wholeCallRow_proven, notes := askLimits ++ "__name__ is a str. That a FullArgSpec has no name twice and not more defaults than parameters is a condition of the second part. The difftests check on real functions and methods that getcallargs raises exactly if the call does, and has the same values, unless a keyword names a positional-only parameter: getcallargs takes that." },
  { id := "inspect-from-function", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_from_function"]
    statement := "What is no function must be like one, else it is a TypeError with the repr. A true __text_signature__ goes to _signature_fromstr with the class, the object and skip_bound_arg, and nothing else is read. Else __code__, the annotations by get_annotations with globals, locals, eval_str and the format, __defaults__ and __kwdefaults__ are read, in this order, and any exception passes. The result is a new object of the class; its parameters are checked exactly if the object is no function. For every function that def can make, with any other local variables, the parameters are those that were written, in this order, each with its kind; the defaults belong to the last positional ones, __kwdefaults__ and the annotations are looked up by name, and the return annotation is that for 'return'. No other function has this outcome. Eight wrong ones are refuted for the reads, such as: the parameters are never checked; they always are; eval_str is dropped; and four for the parameters."
    source := "Lib/inspect.py:2328-2417", status := .proven
    prop := ``WholeFunctionRow, thm := some ``wholeFunctionRow_proven, notes := limits ++ "get_annotations and _signature_fromstr are questions, asked with these arguments. The model also has the functions that def cannot make: names that are no identifiers ('.0' of a comprehension), and __defaults__ that are longer than the parameters, where the signature is wrong (known upstream as gh-140380); the difftest has all these, and the second part of the statement leaves them out." },
  { id := "inspect-getfullargspec", pyFile := "Lib/inspect.py"
    pyFns := ["getfullargspec"]
    statement := "_signature_from_callable is asked for the signature of the object with follow_wrapper_chains=False, skip_bound_arg=False, eval_str=False, the class Signature and the given annotation_format, so the first parameter of a bound method stays and __wrapped__ is not followed. Every Exception of it becomes TypeError('unsupported callable'), and any other exception passes. From the signature: args are the positional-only names and then the plain ones, varargs and varkw the names of these kinds or None, defaults those of positional parameters in order, kwonlyargs and kwonlydefaults the names and defaults of keyword-only ones, and annotations that for return first and then one for each parameter that has it. No other function has this outcome. Four wrong ones are refuted for the call, such as: wrappers are followed; the object of a method is taken away; the format is dropped; and five for the fields."
    source := "Lib/inspect.py:1300-1358", status := .proven
    prop := ``SpecRow, thm := some ``specRow_proven, notes := askLimits ++ "What is stored in the Signature is a function of the object that comes back. Empty lists stand for None in defaults and kwonlydefaults. No parameter has the name return, which is a keyword." },
  { id := "inspect-bound-signature", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_bound_method"]
    statement := "For a signature that the constructor lets pass: without a parameter, or with a keyword-only one or **kwargs first, ValueError('invalid method signature'); if *args is first, the same signature; else the signature without its first parameter, whose rules hold again. The function takes a call with the object in front exactly if this signature takes the call, with the same values, unless a keyword has the name of the first parameter. Four wrong functions are refuted, such as: *args is taken away."
    source := "Lib/inspect.py:2052-2070", status := .proven
    prop := ``BoundRow, thm := some ``boundRow_proven, notes := limits },
  { id := "inspect-bound-takes", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_bound_method"]
    statement := "The signature of a bound method takes exactly the calls that the method takes. False: for def m(self, **kw), inspect.signature(C().m) takes self=2, and the call C().m(self=2) is a TypeError for multiple values."
    source := "Lib/inspect.py:2058-2061", status := .refuted
    prop := ``BoundTakes, thm := some ``boundTakes_refuted, notes := limits, bug := some "corelibs-inspect-bound-method-self" },
  { id := "inspect-cleandoc", pyFile := "Lib/inspect.py"
    pyFns := ["cleandoc"]
    statement := "The text, with tabs expanded, is cut at line feeds. The first line loses all spaces in front; the others lose as many characters as every line of them that is not blank has spaces in front, or none if all are blank; then the empty lines at both ends go. No other function has this outcome. The function applied twice is the same as once if the first line of the text is not blank, and not so in general: from '\\n  a\\n b' it makes ' a\\nb', and from that 'a\\nb'. Four wrong functions are refuted, such as: the first line counts for the margin; all spaces in front go."
    source := "Lib/inspect.py:826-846", status := .proven
    prop := ``CleanRow, thm := some ``cleanRow_proven, notes := "Limits: the argument is a str; what is no str, which getdoc sorts out before, is not modelled." },
  { id := "inspect-indentsize", pyFile := "Lib/inspect.py"
    pyFns := ["indentsize"]
    statement := "How many white space characters the line has in front after its tabs are expanded, and what comes then is none. No other function has this outcome. Three wrong ones are refuted: a tab is one; only spaces count; the length of the line."
    source := "Lib/inspect.py:704-705", status := .proven
    prop := ``IndentRow, thm := some ``indentRow_proven, notes := "Which characters are white space is a question here; the difftest has the table of the interpreter." },
  { id := "inspect-getmodulename", pyFile := "Lib/inspect.py"
    pyFns := ["getmodulename"]
    statement := "The part of the path after the last slash without the longest of the suffixes with which it ends, or None if it ends with none. No other function has this outcome. Four wrong ones are refuted, such as: the suffixes in the order of the list; the directory stays; the name up to its first dot."
    source := "Lib/inspect.py:879-887", status := .proven
    prop := ``ModNameRow, thm := some ``modNameRow_proven, notes := "Limits: os.path.basename is that of posixpath, and the path is a str. importlib.machinery.all_suffixes() is a list of strs that are not empty." },
  { id := "inspect-getattr-static", pyFile := "Lib/inspect.py"
    pyFns := ["getattr_static", "_check_instance", "_check_class", "_shadowed_dict", "_shadowed_dict_from_weakref_mro_tuple"]
    statement := "_shadowed_dict: the first __dict__ in the classes of the mro that the interpreter did not make there, if there is one. _check_class: the value in the first class of the mro that has the name, where classes whose metaclass has such a __dict__ are passed over. _check_instance: the value in the dict of the object, or nothing without a dict, or a TypeError if __dict__ is no dict; an exception of the lookup of __dict__ that is no AttributeError passes. getattr_static: if the object and its class both have the name, the value of the class if that is a data descriptor (its type has __get__, and __set__ or __delete__), and else that of the object; if one has it, that; for a class then its metaclass; then the default, or an AttributeError with the name. The dict of an object is not read if one of its classes has a __dict__ of its own, unless that is a member descriptor. No other functions have these outcomes. Six wrong getattr_static are refuted, such as: the object always wins; the metaclass is not looked at; and three for each helper."
    source := "Lib/inspect.py:1710-1723, 1728-1743, 1754-1756 and 1770-1806", status := .proven
    prop := ``StaticRow, thm := some ``staticRow_proven, notes := "This is for classes whose metaclasses have no __getattribute__ of their own, which entry.__dict__ would call: see inspect-getattr-static-quiet and inspect-getattr-static-runs. Limits: the type, the mro and the dict of a class, and the dict of an instance, are slots that do not change during the call. A str is found in a dict by its value; keys that are no strs, and dicts of a subclass, are not modelled. Weak references and the cache of the helper are not modelled, as the classes live. " },
  { id := "inspect-getattr-static-quiet", pyFile := "Lib/inspect.py"
    pyFns := ["getattr_static", "_check_class"]
    statement := "If no metaclass of the classes in the mro has a __getattribute__ of its own, the search of _check_class, with entry.__dict__ as an ordinary attribute, changes nothing outside, and finds what the statement on getattr_static says."
    source := "Lib/inspect.py:1719-1723", status := .proven
    prop := ``StaticQuiet, thm := some ``staticQuiet_proven, notes := "Limits: the type, the mro and the dict of a class, and the dict of an instance, are slots that do not change during the call. A str is found in a dict by its value; keys that are no strs, and dicts of a subclass, are not modelled. Weak references and the cache of the helper are not modelled, as the classes live. " },
  { id := "inspect-getattr-static-runs", pyFile := "Lib/inspect.py"
    pyFns := ["getattr_static", "_check_class"]
    statement := "The search of _check_class runs no code of the classes. False: entry.__dict__ calls the __getattribute__ of the metaclass of entry."
    source := "Lib/inspect.py:1719-1723", status := .refuted
    prop := ``NoCode, thm := some ``noCode_refuted, notes := "Limits: the type, the mro and the dict of a class, and the dict of an instance, are slots that do not change during the call. A str is found in a dict by its value; keys that are no strs, and dicts of a subclass, are not modelled. Weak references and the cache of the helper are not modelled, as the classes live. ", bug := some "corelibs-inspect-getattr-static-metaclass" },
  { id := "inspect-findclass", pyFile := "Lib/inspect.py"
    pyFns := ["_findclass"]
    statement := "The module sys.modules.get(func.__module__), or None if it is not there; then the attributes named in func.__qualname__ without the last part, one after the other; None if the end is no class. No other function has this outcome. Three wrong ones are refuted: the last part is followed too; the end need not be a class; a missing module is an error."
    source := "Lib/inspect.py:708-715", status := .proven
    prop := ``FindclassRow, thm := some ``findclassRow_proven, notes := askLimits ++ "The cut of __qualname__ at its dots is a question." },
  { id := "inspect-finddoc", pyFile := "Lib/inspect.py"
    pyFns := ["_finddoc"]
    statement := "For a class, if search_in_class is true: the first __doc__ in its mro that is not None, where object and classes without a __doc__ are passed over, else None. For a method, a function, a builtin, a property, a cached property and a descriptor, tried in this order: the class that owns it and its name there; None if a function, a property, a cached property or a descriptor is not the object of that name in its class; for a member descriptor of a class whose __slots__ is a dict with the name, the text in it; else the first __doc__ that is not None of the objects of that name in the mro of the owner. The questions are asked in the stated order and their exceptions pass, except the AttributeErrors in the two walks along the mro. No other function has this outcome. Six wrong ones are refuted, such as: the text of object counts; the first class ends the search; search_in_class does not matter."
    source := "Lib/inspect.py:718-782", status := .proven
    prop := ``FinddocRow, thm := some ``finddocRow_proven, notes := askLimits ++ "The items of an mro are read before the walk starts. The two strs that are joined for a builtin are one question with their comparison; self.__qualname__ and obj.__qualname__ are read before it." },
  { id := "inspect-getowndoc", pyFile := "Lib/inspect.py"
    pyFns := ["_getowndoc"]
    statement := "What object.__getattribute__ gives for __doc__; None if that is None, or if the object is not type and its class has a str equal to it as its __doc__; None too if any of the questions, the comparison included, raises an AttributeError. No other function has this outcome. Four wrong ones are refuted: the text of the class counts; no text counts; a missing text is an error; every exception is None."
    source := "Lib/inspect.py:787-797", status := .proven
    prop := ``OwndocRow, thm := some ``owndocRow_proven, notes := askLimits },
  { id := "inspect-getdoc", pyFile := "Lib/inspect.py"
    pyFns := ["getdoc"]
    statement := "The __doc__ of the object, or with fallback_to_class_doc=False what _getowndoc gives; if that is None, what _finddoc gives with search_in_class=inherit_class_doc. The result is cleandoc of it if it is a str, else None. An AttributeError of the first question and an AttributeError or a TypeError of _finddoc give None; other exceptions pass. No other function has this outcome. Five wrong ones are refuted, such as: the text is not cleaned; _finddoc is not asked; a flag does not matter."
    source := "Lib/inspect.py:805-819", status := .proven
    prop := ``GetdocRow, thm := some ``getdocRow_proven, notes := askLimits },
  { id := "inspect-getmembers", pyFile := "Lib/inspect.py"
    pyFns := ["_getmembers", "getmembers", "getmembers_static"]
    statement := "The names are those of dir(object) and, for a class, those of the DynamicClassAttributes in the dicts of its __bases__, up to the first AttributeError there. For each name in this order: what the getter gives, or, if that is an AttributeError or the name was taken before, the value in the first dict of the mro of a class that has the name; without such a value there is no entry. An entry stays if the predicate is false as an object or its answer is true. The result is the only list whose names go up and in which the entries of one name stay in their order. The getter of getmembers is getattr and that of getmembers_static is getattr_static. No other functions have these outcomes. Five wrong ones are refuted for _getmembers, such as: not sorted; the predicate does not matter; and three for each of the other two, among them the getter of the other one."
    source := "Lib/inspect.py:486-525, 530 and 544", status := .proven
    prop := ``MembersRow, thm := some ``membersRow_proven, notes := askLimits ++ "dir gives a list of strs, and the keys of the dicts are strs. A dict and a list of bases are read before the walk over them. The getter of getmembers_static is the model of the statement on getattr_static, which changes nothing outside." },
  { id := "inspect-getfile", pyFile := "Lib/inspect.py"
    pyFns := ["getfile", "getsourcefile", "getabsfile"]
    statement := "getfile: a module gives its __file__ if that is true, a class the true __file__ of its module; else the object goes from a method to its function, from a function to its code, from a traceback to its frame, from a frame to its code, and a code gives co_filename. The errors have their exact texts: a TypeError for what is built in or of another kind, an OSError for a class of __main__ without a file. getsourcefile: that name, where a bytecode suffix becomes .py; None for the suffix of an extension or .fwork; the name if linecache has it, if it exists, or if getmodule finds a module with a loader; else None. getabsfile: the given name, or the source file, or the file, made absolute. All questions come in the stated order. No other functions have these outcomes; four, four and three wrong ones are refuted, such as: every class is built in; a .so passes; the given name does not matter."
    source := "Lib/inspect.py:851-875, 893-915 and 922-924", status := .proven
    prop := ``FilesRow, thm := some ``filesRow_proven, notes := askLimits ++ "File names are strs. getmodule is a question here, with its caches; so are os.path.exists, splitext, abspath with normcase, and the lists of suffixes." },
  { id := "inspect-findsource", pyFile := "Lib/inspect.py"
    pyFns := ["findsource"]
    statement := "The name of the source file, for which linecache.checkcache is called, or the name of the file if it begins with < and ends with > and not with .fwork; the lines from linecache, with the dict of the module if there is one, and for a name that begins with < and an object with __code__ from the code if there are none; then 0 for a module, and one less than __firstlineno__ for a class or co_firstlineno for a code. Each other case is an OSError with its exact text, among them a first line that is not in the file, and a class whose vars give a TypeError or a KeyError. No other function has this outcome. Five wrong ones are refuted, such as: numbers from 1; linecache is not checked; a line behind the end passes."
    source := "Lib/inspect.py:989-1038", status := .proven
    prop := ``FindRow, thm := some ``findRow_proven, notes := askLimits ++ "linecache, getmodule and the subtraction of 1 are questions here. A list of lines is a list of strs. The number is an int; it is -1 for a co_firstlineno of 0." },
  { id := "inspect-getsourcelines", pyFile := "Lib/inspect.py"
    pyFns := ["getsourcelines", "getsource"]
    statement := "getsourcelines: the object without its wrappers is given to findsource; a traceback becomes its frame; for a module and for a frame whose code has the name <module>, all lines and 0; else getblock of the lines from the first one on, and its number plus 1. getsource: these lines put together. No other functions have these outcomes; four and three wrong ones are refuted, such as: a wrapper is not followed; the numbers start at 0; only the first line."
    source := "Lib/inspect.py:1173-1184 and 1192-1193", status := .proven
    prop := ``SourceRow, thm := some ``sourceRow_proven, notes := askLimits ++ "getblock is a question here; the statement on getblock says what it gives. The first number is the recursion limit, for unwrap." },
  { id := "inspect-getcomments", pyFile := "Lib/inspect.py"
    pyFns := ["getcomments"]
    statement := "None if findsource raises an OSError or a TypeError. For a module: the lines from the first one that is not blank and not a bare #, without a first line #!, as long as they begin with #, with tabs expanded. Else the lines directly above the first one that are comments with the same indent, without that indent, and without the bare # at both ends; the text may be empty then. None if there is no such comment, or if the number of the first line is not positive. No other function has this outcome. Seven wrong ones are refuted, such as: #! counts; only the nearest line; the exception passes."
    source := "Lib/inspect.py:1045-1083", status := .proven
    prop := ``CommentsRow, thm := some ``commentsRow_proven, notes := askLimits ++ "Which characters are white space is a parameter; the difftest has the table of the interpreter." },
  { id := "inspect-getblock", pyFile := "Lib/inspect.py"
    pyFns := ["getblock", "BlockFinder.__init__", "BlockFinder.tokeneater"]
    statement := "tokeneater: the new state and whether EndOfBlock is raised, for every state and token: before the start, in a line that is passed, and in the block. __init__ gives the first state. getblock: the lines up to the last one of the state at the first token that raises EndOfBlock; without such a token, up to that of the state at the end or at an IndentationError; a SyntaxError with the word unmatched counts as a NEWLINE at the last token; any other exception of the tokens passes, a TokenError too. No other functions have these outcomes; three or four wrong ones for each are refuted, such as: a comment always counts; the first DEDENT ends the block; all lines."
    source := "Lib/inspect.py:1090-1096, 1099-1144 and 1148-1163", status := .proven
    prop := ``BlockRow, thm := some ``blockRow_proven, notes := "Limits: the tokens and how they end are given; tokenize is not modelled here. If the word unmatched comes before the first token, the code raises an UnboundLocalError, which is an error without a type here; the tokenizer of 3.15.2 with these options was not seen to do so." },
  { id := "inspect-getblock-law", pyFile := "Lib/inspect.py"
    pyFns := ["getblock"]
    statement := "For the tokens of a described source, getblock gives the lines of the definition. A definition with decorators, blank lines, comments and async in front, a header, and an indented body of lines and nested blocks: the lines up to the last line of code of the body or the last comment behind it that is indented at least as much as the body, whatever follows. A definition on one line: the lines up to its NEWLINE, if code, a DEDENT or the end follows. Any other line, such as one with a lambda: up to its NEWLINE."
    source := "Lib/inspect.py:1098-1163", status := .proven
    prop := ``BlockLaw, thm := some ``blockLaw_proven, notes := "The difftest makes such sources, gives them to the real getblock and compares with the lines it wrote." },
  { id := "inspect-walktree", pyFile := "Lib/inspect.py"
    pyFns := ["walktree"]
    statement := "The list sorted by module and name, where classes with equal names stay in their order; for each class the pair of it and its bases, and behind it, if children has a list for it, the tree of that list as a nested list. There is at most one result; there is one if every child is higher than its parent, as for subclasses, and sorting twice changes nothing. Five wrong functions are refuted, such as: sorted by the name alone; the children of the children are left out."
    source := "Lib/inspect.py:1196-1204", status := .proven
    prop := ``WalkRow, thm := some ``walkRow_proven, notes := "Limits: __module__, __name__ and __bases__ of a class are read without running code, and the names are strs. The code sorts the lists it is given in place; the model gives the result only. If classes were their own children the code would end with a RecursionError; there is no tree then." },
  { id := "inspect-getclasstree", pyFile := "Lib/inspect.py"
    pyFns := ["getclasstree"]
    statement := "children has for each base, in the order in which they are met, the given classes that are put under it, each once; with unique=True a class is put only under its bases up to the first one that is itself given. The roots are the given classes without bases, and then the bases that are not given, each once. The result is the tree of the roots. At most one result; four wrong functions are refuted, such as: unique does not matter; a base that is not given is left out."
    source := "Lib/inspect.py:1206-1230", status := .proven
    prop := ``TreeRow, thm := some ``treeRow_proven, notes := "Limits as for walktree. The classes are given as a list and compared by identity." },
  { id := "inspect-getclasstree-unique", pyFile := "Lib/inspect.py"
    pyFns := ["getclasstree"]
    statement := "With unique=True exactly one entry appears for each class in the given list. False: C(A, B) alone in the list appears under A and under B."
    source := "Lib/inspect.py:1206-1230", status := .refuted
    prop := ``UniqueOnce, thm := some ``uniqueOnce_refuted, notes := "The sentence is in Doc/library/inspect.rst:1255-1256 and in the docstring, :1211-1213. The loop stops only at a base that is given, :1224.", bug := some "corelibs-inspect-getclasstree-unique" },
  { id := "inspect-formatannotation", pyFile := "Lib/inspect.py"
    pyFns := ["formatannotation"]
    statement := "A str as it is if quote_annotation_strings is false; an object whose __module__ is 'typing' by its repr, without 'typing.' at the start of each word; a generic alias by its str; a class by its __qualname__, with its __module__ and a dot in front unless that is builtins or the base; a ForwardRef by __forward_arg__; anything else by its repr. The questions come in this order, and an exception of one ends it; a missing __module__ of the annotation itself counts as None. Seven wrong functions are refuted, such as: 'typing.' goes in the middle of a word too; the module is always in front."
    source := "Lib/inspect.py:1373-1389", status := .proven
    prop := ``AnnotRow, thm := some ``annotRow_proven, notes := askLimits ++ "The assumption is that the letters of 'typing.' are in the class of the regular expression, which they are. re.sub is written here as the removal at the start of each longest run of word characters and dots. The comparison of a module with 'typing' and the joining with a dot are questions, as a module may be of any kind." },
  { id := "inspect-formatannotationrelativeto", pyFile := "Lib/inspect.py"
    pyFns := ["formatannotationrelativeto"]
    statement := "__module__ of the object is read once, None if it is not there; the result is a function that gives formatannotation of its argument with that as the base module. Stated for the function and for what it gives. Four wrong functions are refuted, such as: the module does not matter; every exception is None."
    source := "Lib/inspect.py:1391-1395", status := .proven
    prop := ``RelativeRow, thm := some ``relativeRow_proven, notes := askLimits ++ "See the statement on formatannotation." },
  { id := "inspect-formatargvalues", pyFile := "Lib/inspect.py"
    pyFns := ["formatargvalues"]
    statement := "For each name formatarg(name), then locals[name], then formatvalue of that, and the two texts together; then *varargs and **varkw in the same way with their own functions, each only if it is true; all with a comma and a space between them, in parentheses. An exception of a function or of the lookup ends it. Five wrong functions are refuted, such as: the value is looked up before the name is formatted; **kwargs is left out."
    source := "Lib/inspect.py:1398-1419", status := .proven
    prop := ``ArgvaluesRow, thm := some ``argvaluesRow_proven, notes := askLimits ++ "args is a list, and the functions give strs. The four default functions are checked only by the difftest, on one call." },
  { id := "inspect-user-method", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_get_user_defined_method"]
    statement := "None if the class has no such attribute or it is None, or if it, or with follow_wrapper_chains what it wraps, is of one of the four types of builtin methods; else the attribute, bound to the class by its __get__ unless the name is __new__. __new__ is read with getattr, any other name with getattr_static. Six wrong functions are refuted, such as: one that wraps a builtin passes; __new__ is bound too."
    source := "Lib/inspect.py:1926-1953", status := .proven
    prop := ``UserRow, thm := some ``userRow_proven, notes := askLimits ++ "getattr_static and unwrap with the stop condition are questions here; both have statements of their own." },
  { id := "inspect-from-callable-helper", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_from_callable"]
    statement := "Which object is asked, and in which order. What is not callable is a TypeError. A method: the signature of __func__, bound if skip_bound_arg. With follow_wrapper_chains the object is unwrapped first, and may be a method again. Then a __signature__ that is not None, which must be a Signature; a partialmethod, where the first parameter of the function goes in front of the signature of the rest, positional-only if there are placeholders; a partial; a function or what is like one; a builtin; a class: __call__ of its metaclass, then of __new__ and __init__ the one that comes first in the mro, then a __text_signature__, then that of object; and any other object: its __text_signature__, then __call__ of its class. The errors have their exact texts. No other function has this outcome; the ten branches are taken by examples, and ten wrong functions are refuted."
    source := "Lib/inspect.py:2429-2629", status := .proven
    prop := ``SigRow, thm := some ``sigRow_proven, notes := askLimits ++ "The helpers that make a signature (_signature_bound_method, _signature_get_partial, _signature_from_function, _signature_from_builtin, _signature_fromstr) are questions here, so this says nothing on their result. The number counts the calls of the function in itself; the end of the count stands for a RecursionError. That skip_bound_arg, globals, locals, eval_str, annotation_format and the class are passed on to the helpers is not in the statement; the difftest checks it." },
  { id := "inspect-from-callable", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.from_callable", "signature"]
    statement := "Both are one call of _signature_from_callable: with skip_bound_arg=True, with follow_wrapped as follow_wrapper_chains, with globals, locals, eval_str and annotation_format as the caller gave them, and with the class that from_callable is called on, which is Signature for signature. The helpers may answer differently for each choice of these options, and what _signature_from_callable then does is in the statement on it. No other functions have these outcomes. Seven wrong ones are refuted for from_callable and six for signature, such as: eval_str is dropped; globals and locals change places; a subclass gives a Signature."
    source := "Lib/inspect.py:3054-3061 and 3340-3345", status := .proven
    prop := ``OptionsRow, thm := some ``optionsRow_proven, notes := askLimits ++ "The number bounds the calls of _signature_from_callable in itself." },
  { id := "inspect-partial", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_get_partial"]
    statement := "A ValueError with the repr of the partial object if bind_partial refuses the arguments, where extra_args stand in front; else a signature made of two groups of parameters. A parameter that has a value by position is gone; if the value is functools.Placeholder it stays, positional-only and without a default. One that has a value by name keeps it as its default. From the first positional-or-keyword one of these on, all are keyword-only and go to the end in their order, and *args is gone. The parameters in this order are checked like those of any Signature. No other function gives this for every signature and call: six wrong ones are refuted, such as: an argument given by name goes away; the parameters behind it keep their kind; the placeholder counts as a value. Five examples show each case."
    source := "Lib/inspect.py:1956-2044", status := .proven
    prop := ``PartialRow, thm := some ``partialRow_proven, notes := "Limits: the parameters have different names, as in every Signature; args and keywords of the partial are a tuple and a dict. That the new signature takes exactly the calls of the partial is not proved here: it fails where bind_partial takes too much, see inspect-bind-partial-takes." },
  { id := "inspect-from-builtin", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_from_builtin"]
    statement := "A TypeError with the repr for what _signature_is_builtin refuses; a ValueError with the repr if __text_signature__ is missing or not true; else what _signature_fromstr gives for that text. No other function has this outcome. Four wrong ones are refuted, such as: any object with a text passes; without a text the text None is read."
    source := "Lib/inspect.py:2307-2320", status := .proven
    prop := ``FromBuiltinRow, thm := some ``fromBuiltinRow_proven, notes := askLimits ++ "_signature_fromstr is a question here and is not modelled." },
  { id := "inspect-getclosurevars", pyFile := "Lib/inspect.py"
    pyFns := ["getclosurevars"]
    statement := "A method is its function; what is no function then is a TypeError with the repr. nonlocals: each free variable with the value of its cell, where an empty cell is a ValueError. globals: each name of a LOAD_GLOBAL that the globals have, with its value there; builtins: each other one that the builtins have, which are __builtins__ of the globals, or the dict of that module, or else those of the module builtins; unbound: the other names of a LOAD_GLOBAL and every name of a LOAD_ATTR. This fixes the result up to the order of the dicts and the set. Six wrong functions are refuted for the names and three for the kind of object, such as: the builtins go before the globals; every name of the code counts."
    source := "Lib/inspect.py:1520-1573", status := .proven
    prop := ``ClosureRow, thm := some ``closureRow_proven, notes := askLimits ++ "The instructions, as dis gives them, and the attributes of the function are given; the names in co_freevars are different. __builtins__ is a dict or a module, and the dict that it is or has (:1550-1551) is a function that is given; the difftest has both kinds." },
  { id := "inspect-getargvalues", pyFile := "Lib/inspect.py"
    pyFns := ["getargvalues"]
    statement := "f_code of the frame is read first; for what is no code object, a TypeError with its repr; then the names as getargs gives them; then f_locals. If the names of the code are the positional ones, the keyword-only ones, *args and **kwargs if its flags have them, and more, args is the first two together, and varargs and keywords are the names of the others or None. No other function has this outcome. Five wrong ones are refuted, such as: another attribute for f_locals; the locals are read first; what is no code object has no names."
    source := "Lib/inspect.py:1370-1371 and 1242-1259", status := .proven
    prop := ``ArgValuesRow, thm := some ``argValuesRow_proven, notes := askLimits ++ "What is stored in a code object is a function of the object. A code object with fewer names than it counts, which the interpreter never makes, is in the model but not in the statement on the names." },
  { id := "inspect-classify", pyFile := "Lib/inspect.py"
    pyFns := ["classify_class_attrs"]
    statement := "The names are those of dir(cls) and then, for each class in the mro, those of the DynamicClassAttributes in its __dict__ whose fget is not None. For each name in turn: getattr(cls, name), but not for __dict__ and not for a name that already has an entry; an Exception counts as no object. The home of the object is its __objclass__, if that is the class or in its mro; else the last class of the mro whose attribute is this object, and after that the last metaclass (type and object do not count) whose __getattr__ gives it. Then the first class, or after them metaclass, that has the name in its __dict__ is the home, unless a metaclass is that already. Without a home there is no entry. The kind goes by the object in the dict: static method, class method or property, and then this object stands in the entry; else the object of getattr, or that of the dict if that is None, is a method if isroutine holds of it, or data. No other function has this outcome. Six wrong ones are refuted, such as: an exception of getattr passes; the metaclasses are not looked at; the object of a static method is that of getattr; the class that is asked is always the home. One example has every case."
    source := "Lib/inspect.py:576-660", status := .proven
    prop := ``PyLean.CoreLibs.InspectMod.Cmd.ClassifyRow, thm := some ``PyLean.CoreLibs.InspectMod.Cmd.classifyRow_proven, notes := askLimits ++ "Classes are compared by identity. isroutine is the function of the entry on it. A name may have two entries, one from dir and one as a DynamicClassAttribute; the comment at :581 says so." },
  { id := "inspect-getmodule", pyFile := "Lib/inspect.py"
    pyFns := ["getmodule"]
    statement := "A module is its own. What has __module__ has sys.modules.get of that. Then the module whose name modulesbyfile has for the given file name. Then the same for the absolute file name, where a TypeError or FileNotFoundError is the result None. If it is not known, all of sys.modules are gone through: a module with a __file__ that _filesbymodname does not have under this name is written there, and its absolute file and the real path of that are written to modulesbyfile with its __name__; then the file is looked up again. Then __main__, and then builtins, if its attribute with the __name__ of the object is the object; else None. Each read, its order and each exception that passes is in the statement. No other function has this outcome. Five wrong ones are refuted, such as: the given file name does not matter; the other modules are not looked at; builtins goes before __main__."
    source := "Lib/inspect.py:931-974", status := .proven
    prop := ``PyLean.CoreLibs.InspectMod.Cmd.GetmoduleRow, thm := some ``PyLean.CoreLibs.InspectMod.Cmd.getmoduleRow_proven, notes := askLimits ++ "getabsfile is the function of the entry on it. sys.modules does not change while its copy is gone through." },
  { id := "inspect-cli-details", pyFile := "Lib/inspect.py"
    pyFns := ["_get_details_for_cli"]
    statement := "The module that getmodule finds for the target, if there is one, takes the place of the module that the name was looked up in. The source file is getsourcefile of the target, or of the module if that raises an Exception, or None if this does too. The target is reported as the __name__ of the module, and for another object with ':' and its __qualname__, or, without a true one, what the caller wrote behind the first ':'; if its source is <frozen name>, the __file__ of the module is taken. The dict has target, origin, cached (of the __spec__, read each time) and source; alias, if the caller wrote another name; for a module the repr of the loader and, if it has a __path__, its text; for another object with a source the line number of findsource; and an error, by whether the module is a builtin one, if there is no source, or if findsource raises an Exception. No other function has this outcome. Five wrong ones are refuted, such as: the module that was looked in is always reported; the alias is left out; the line counts from 1."
    source := "Lib/inspect.py:3373-3426", status := .proven
    prop := ``PyLean.CoreLibs.InspectMod.Cmd.DetailsRow, thm := some ``PyLean.CoreLibs.InspectMod.Cmd.detailsRow_proven, notes := askLimits ++ "getmodule, getsourcefile and findsource are the functions of the entries on them. __name__ and a true __qualname__ are strs." },
  { id := "inspect-cli-render", pyFile := "Lib/inspect.py"
    pyFns := ["_render_details_for_cli"]
    statement := "Lines that each end in a line feed: Target, with (looked up as \"alias\") behind it if there is a true alias; Origin; Source; Cached; then, if there is a true loader, Loader and, if they are true, Submodule search paths; else the error, if there is a true one, or Line and the number. A key that is missing is a KeyError. No other function has this outcome for every dict. Four wrong ones are refuted, such as: no line feed at the end; the error of a module is shown; a missing number is None."
    source := "Lib/inspect.py:3429-3456", status := .proven
    prop := ``PyLean.CoreLibs.InspectMod.Cmd.RenderRow, thm := some ``PyLean.CoreLibs.InspectMod.Cmd.renderRow_proven, notes := askLimits ++ "A str in the dict is a text here. The text of target is taken once; the source takes it at :3432 or :3436." },
  { id := "inspect-main", pyFile := "Lib/inspect.py"
    pyFns := ["_main"]
    statement := "The errors of sys.stdout are set to backslashreplace, then sys.argv[1:] is parsed: one required argument, and -d or --details; -h prints the help and exits with 0, an error prints the usage and exits with 2. The part in front of the first ':' is imported; an Exception there prints one line with the name, the class and the text to sys.stderr and exits with 2. If there is a ':', the rest, cut at each '.', is looked up attribute by attribute, where an exception passes. The details are made in any case. With -d they are printed; else an error in them is the argument of sys.exit, and without one the source is printed. No other function has this outcome. Four wrong ones are refuted, such as: -d does not matter; an object without a source exits with 0; what stands behind the ':' is not looked up. Five examples show the ways out."
    source := "Lib/inspect.py:3465-3507", status := .proven
    prop := ``PyLean.CoreLibs.InspectMod.Cmd.MainRow, thm := some ``PyLean.CoreLibs.InspectMod.Cmd.mainRow_proven, notes := askLimits ++ "The parser is the model of argparse in CoreLibs/Cli; it writes a required argument as an optional one with an error if it is missing. The texts of the help and of the usage are not in the statement. getsource and the two functions for the details are those of the entries on them." },
  { id := "inspect-strip-non-python-syntax", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_strip_non_python_syntax"]
    statement := "For every str and every tokenizer: an empty text is given back with None. Else the lines that are not empty are encoded as ASCII, with a UnicodeEncodeError for other characters, and tokenized; the first token must be the encoding (AssertionError, or StopIteration without tokens). A second '$' operator is an AssertionError, before an exception that the tokenizer raises later. Else the result is the texts of the tokens without the '$', one after the other, a space after each comma, without the white space around them and without line feeds, and the number of comma operators before the '$', or None without one. Nine wrong functions are refuted."
    source := "Lib/inspect.py:2110-2156", status := .proven
    prop := ``StripRow, thm := some ``stripRow_proven, notes := "The tokenizer is another module and is any function from the lines to tokens and an exception at their end; the difftest gives the model what tokenize.tokenize gives. The argument is a str: None, which the body gives back too, is left out. The text of the UnicodeEncodeError is not stated." },
  { id := "inspect-fromstr", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_fromstr"]
    statement := "The text without the marks is parsed as 'def foo<text>: pass'; a SyntaxError is a ValueError with the repr of the object and ' builtin has invalid signature', and other exceptions pass. The module is that named by __module__ of the object, or, if this is false or missing, of its __objclass__. The parameters come in the order positional-only, positional, *args, keyword-only, **kwargs, each with its kind and default; an annotation is a ValueError. In a default every name and dotted name is replaced by its value in the module, or after a NameError among sys.modules, which must be a constant of a simple class, and +, - and | of two constants by the result, left side first, in every node of the tree; then it is evaluated as a literal; a ValueError of all this is the ValueError above, and other exceptions pass. With a '$' and no parameter it is an AssertionError; else the first parameter goes, if __self__ is a module, or is not None and skip_bound_arg is on, and becomes positional-only otherwise. The class gets the parameters and checks them, without a return annotation. 21 wrong functions are refuted."
    source := "Lib/inspect.py:2159-2304", status := .proven
    prop := ``FromstrRow, thm := some ``fromstrRow_proven, notes := askLimits ++ " ast.parse, eval of a name, ast.literal_eval, the sum of two values and sys.modules are any functions of the state outside (ast.parse of the text alone); the parsed text is a function definition, since it begins with def foo and has no line feed. The parameters are finished Parameter objects of the class Parameter, a subclass of Signature with another _parameter_cls is left out." },
  { id := "inspect-bind-exact-law", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind", "Signature.bind"]
    statement := "The exact class of calls on which bind and the call of the function differ. For every signature that the constructor lets pass and every call: bind gives each parameter the value that the call gives it, or both are a TypeError, if and only if bind is a TypeError or no keyword has the name of an omitted positional-only parameter that comes behind another omitted positional-only parameter which no keyword names. So bind never refuses a good call, and where the two differ, bind has taken a keyword for a positional-only parameter."
    source := "Lib/inspect.py:3109-3249, 3251-3256", status := .proven
    prop := ``BindExact, thm := some ``bindExact_proven, notes := "The call is the rule of the reference manual, as in the entry inspect-bind-law. Limits: finished parameters with the names of a def; no keyword comes twice. Also tested directly on CPython with real functions: difftest/corelibs_laws.py, inspect-bind-exact-law." },
  { id := "inspect-partial-calls-law", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_get_partial", "Signature._bind"]
    statement := "For g = signature(partial(f, *args, **kw)), where the signature of f is one that the constructor lets pass: the partial object accepts the call (*b, **m) if and only if g accepts it and no keyword of m names a positional-or-keyword parameter of f that args has filled. So g accepts every call that the object accepts. Hypotheses: no argument is functools.Placeholder; no keyword of the partial object names an omitted positional-only parameter that has no default, or that comes behind another omitted one which no keyword names."
    source := "Lib/inspect.py:1956-2044", status := .proven
    prop := ``PartialLaw, thm := some ``partialLaw_proven, notes := "The hypothesis on keywords is needed: see inspect-bind-partial-takes and inspect-bind-takes-calls. A call is by the rule of the reference manual, and the partial object calls f(*args, *b, **{**kw, **m}). Where signature() is a ValueError, nothing is said. A partial object with Placeholder arguments is left out. Also tested directly on CPython with real functions: difftest/corelibs_laws.py, inspect-partial-calls-law." },
  { id := "inspect-signature-text-law", pyFile := "Lib/inspect.py"
    pyFns := ["Signature.__str__", "Signature.format", "Parameter._format"]
    statement := "str(signature) after 'def f' is the header of a function with an equal signature. For every signature that the constructor lets pass, with names that are NAMEs, whose annotations and defaults have texts that are expressions for the same values: the text is '(', pieces with ', ' between them, ')' and, if there is a return annotation, ' -> ' and an expression for it; and the grammar of def reads the pieces as exactly the parameters of the signature, in order, with their names, kinds, annotations and defaults, and accepts them ('/' and '*' where they may stand, defaults after defaults, no name twice)."
    source := "Lib/inspect.py:2791-2812, 3276-3337", status := .proven
    prop := ``TextLaw, thm := some ``textLaw_proven, notes := "The reader is a model of Grammar/python.gram:318-381 over the pieces between the commas. Not modelled, and so not proved: that the tokenizer splits the text into just these pieces, and the compiler. This is what the direct test on CPython covers, with commas, stars, slashes and quotes in the values: difftest/corelibs_laws.py, inspect-signature-text-law, which compiles the text and compares the signatures, also with max_width. Values are taken up to equality; the texts do not change the state. The constructor lets keywords pass as names of positional-only parameters, and such a signature is no header." }
]
end PyLean.CoreLibs.InspectMod
