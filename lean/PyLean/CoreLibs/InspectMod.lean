import PyLean.Registry
import PyLean.CoreLibs.InspectMod.Rows

/-! Lib/inspect.py. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean.Registry

/-- What the entries on signatures take for granted. -/
def limits : String := "The objects of the user (defaults, annotations, arguments) are any functions of a state outside: their __eq__, __bool__, __hash__, __repr__ may raise, answer differently each time, and give any object. Limits: an object equals another in Lean if it is the same one; what they do does not change the signature that is being read; the parameters in a signature are finished Parameter objects, whose slots are all set, and the mapping of a signature has the names of its parameters as keys; names are strs and not of a subclass of str with methods of its own; subclasses of Parameter, Signature and BoundArguments with their own __init__ or methods are not modelled, and the text of an AttributeError for a slot that is not set is that for the class itself; __cause__ is not modelled. "
def entries : List PyLean.Registry.Entry := [
  { id := "inspect-parameter-kind", pyFile := "Lib/inspect.py"
    pyFns := ["_ParameterKind.__new__", "_ParameterKind.__str__"]
    statement := "__new__ gives a member with the number of members before it as its int and its _value_, and the text of the class body as its description, so the five kinds are 0 to 4 with their descriptions, in the order of the source. __str__ is the name of the member. The bodies are short and constant for each member. Wrong ones are refuted: numbers from 1; the description as the value; the description as the text."
    source := "Lib/inspect.py:2646-2661", status := .proven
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
    source := "Lib/inspect.py:3175-3192 and 3196-3227", status := .refuted
    prop := ``BindTakesCalls, thm := some ``bindTakesCalls_refuted, notes := limits, bug := some "corelibs-inspect-bind-positional-only" },
  { id := "inspect-bind-partial-takes", pyFile := "Lib/inspect.py"
    pyFns := ["Signature._bind", "Signature.bind_partial"]
    statement := "bind_partial takes what later positional arguments can complete to a call. False: for def f(a, /, **kw) the call f(5, a=1) is good, but bind_partial(a=1) is a TypeError, so signature(partial(f, a=1)) is a ValueError."
    source := "Lib/inspect.py:3146-3160", status := .refuted
    prop := ``BindPartialTakes, thm := some ``bindPartialTakes_refuted, notes := limits, bug := some "corelibs-inspect-bind-partial-keyword" },
  { id := "inspect-bound-kwargs-tuple", pyFile := "Lib/inspect.py"
    pyFns := ["BoundArguments.kwargs", "BoundArguments.apply_defaults"]
    statement := "The keywords of the result of bind_partial never have the name of *args, which no keyword can reach. False after apply_defaults: for def f(a, *b), bind_partial() gives the kwargs {'b': ()}."
    source := "Lib/inspect.py:2883-2911 and 2926-2929", status := .refuted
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
    prop := ``BEqRow, thm := some ``bEqRow_proven, notes := limits }
]
end PyLean.CoreLibs.InspectMod
