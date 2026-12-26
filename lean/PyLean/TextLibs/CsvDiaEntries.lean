import PyLean.Registry
import PyLean.TextLibs.CsvDiaWrong

/-! Registry entries of Modules/_csv.c: `dialect_new`, `_call_dialect` and `register_dialect` over any objects (CsvDia*.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry

namespace Csv

def DialectNewBody : Prop := Dia.DialectNewIs Dia.dialectNew
theorem dialectNewBody_proven : DialectNewBody := Dia.dialectNew_is
def CallDialectBody : Prop := Dia.CallDialectIs Dia.callDialect ∧ Dia.CallReuse Dia.callDialect
theorem callDialectBody_proven : CallDialectBody := ⟨Dia.callDialect_is, Dia.callReuse_of Dia.callDialect_is⟩
def RegisterBody : Prop := Dia.RegisterIs Dia.registerDialect
theorem registerBody_proven : RegisterBody := Dia.register_is

end Csv

def csvDiaScope : String := "CsvDia.lean, CsvDiaSpec.lean, CsvDiaWrong.lean. An object is a value of any type, and each attribute read, truth test, dict operation with its __hash__ and __eq__, tp_alloc and __init__ is any function of the state: it can raise any exception, change the registry or anything else, and answer differently the next time. The statement leaves one function (the _unique theorem). Limits: keyword names are distinct exact strings, the keys of a dict; the suggestion after the text about an unexpected keyword is a parameter; the fields of a new instance are written at the end, so what the __del__ of a subclass sees after a failure is textlibs-csv-lineterminator-not-null. Difftest csv.dia runs the C function on scripted objects that log, raise and change the registry."

def csvDiaEntries : List Entry := [
  { id := "textlibs-csv-dialect-new-any", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "dialect_new. Arguments first: more than nine objects, a parameter given by name and by position (the first one), a keyword that names no parameter (the first one) are TypeErrors with their texts. A str as the dialect is looked up: an exception of the lookup is the outcome, an unknown name is csv.Error('unknown dialect'). An instance of _csv.Dialect, given or found, is returned itself when no option is given. Otherwise a new instance: each option that is absent is read from the dialect, delimiter, doublequote, escapechar, lineterminator, quotechar, quoting, skipinitialspace, strict in this order, where an AttributeError or a subclass of it leaves the option absent and any other exception is the outcome; then the eight are converted in the same order, with the defaults ',', True, None, '\\r\\n', '\"', QUOTE_MINIMAL, False, False and the TypeErrors and the OverflowError with their texts; then the first refusal decides: bad \"quoting\" value, quotechar must be set if quoting enabled (quotechar=None without quoting is QUOTE_NONE), and the texts for delimiter, escapechar and quotechar that are a newline, a space where it is skipped, in the line terminator, or equal. When nothing is refused the new object has exactly these settings and the lineterminator object that was given."
    source := "Modules/_csv.c:435-575; docs: Dialects and Formatting Parameters", status := .proven
    prop := ``Csv.DialectNewBody, thm := some ``Csv.dialectNewBody_proven
    notes := csvDiaScope ++ " Wrong functions refuted: every keyword refused, a ValueError swallowed, an instance given back in spite of an option, quotechar=None without quoting refused, every exception of an attribute cleared, only the exact AttributeError cleared." },
  { id := "textlibs-csv-call-dialect-any", pyFile := "Modules/_csv.c", pyFns := ["_call_dialect"]
    statement := "_call_dialect(inst, kwargs) is dialect_new for _csv.Dialect with inst, if any, as the one positional argument and the keywords, whichever they are; its exception is the outcome. Then the __init__ of the class of what it returned runs with the same arguments, if that class has one of its own, and its exception is the outcome; the object is returned. So an instance of _csv.Dialect, or a registered name, given by position or as the keyword dialect with no option, gives that very object after its own __init__, and an unknown name is csv.Error."
    source := "Modules/_csv.c:643-652; Objects/typeobject.c:2470-2533", status := .proven
    prop := ``Csv.CallDialectBody, thm := some ``Csv.callDialectBody_proven
    notes := csvDiaScope ++ " dialect_new is textlibs-csv-dialect-new-any. A new _csv.Dialect has object_init, which does nothing here. Wrong functions refuted: the default dialect on an error, no __init__, keywords dropped beside an instance, __init__ only for an instance given by position." },
  { id := "textlibs-csv-register-any", pyFile := "Modules/_csv.c", pyFns := ["csv_register_dialect"]
    statement := "register_dialect: no argument and more than two are TypeErrors with their texts; a name that is no str is TypeError('dialect name must be a string') before the dialect is looked at; then _call_dialect with the second argument, if any, and the keywords, whose exception is the outcome with nothing registered; then PyDict_SetItem on the registry as the callbacks left it, whose exception, from the __hash__ or __eq__ of the name, is the outcome; then None."
    source := "Modules/_csv.c:1619-1641; docs: register_dialect", status := .proven
    prop := ``Csv.RegisterBody, thm := some ``Csv.registerBody_proven
    notes := csvDiaScope ++ " A __hash__ or __eq__ that changes the registry inside PyDict_SetItem is covered: the store is any function of the state. What a store does to the dict is textlibs-csv-registry and textlibs-csv-subclass-key. Wrong functions refuted: the exception of _call_dialect swallowed, the dialect made before the name is looked at, nothing registered, a third argument ignored." }
]

end PyLean.TextLibs
