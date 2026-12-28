import PyLean.Registry
import PyLean.TextLibs.Rt.LogHand

/-! Entries of `_install_handlers` and `_install_loggers` on actual registries; the difftest is textlibs_loginst.py. -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

open PyLean PyLean.Registry

def rtEntries4 : List Entry := [
  { id := "rt-logging-install-loggers", pyFile := "Lib/logging/config.py", pyFns := ["_install_loggers", "_handle_existing_loggers"]
    statement := "When _install_loggers(cp, handlers, disable_existing) returns: the root and each logger that a section names as its qualname have the level of the section (the old one, or NOTSET for a new logger, without the option level) and exactly the handlers of the option handlers, each once and in the order of their first mention; a named logger also has propagate (1 without the option) and disabled = 0, and with two sections for one qualname they act one after the other. Of the loggers that were there and that no section names, those whose name begins with the qualname of a section and a dot, where that qualname was in the registry too, get level NOTSET, no handlers and propagate True and keep their disabled; all others get disabled = disable_existing and keep the rest. A PlaceHolder stays one. Nothing else is new in the registry but PlaceHolders for names above a qualname."
    source := "Lib/logging/config.py:180-200, 202-285; Doc/library/logging.config.rst (disable_existing_loggers)", status := .proven
    prop := ``Rt.Li.InstallLoggersIs, thm := some ``Rt.Li.installLoggersIs_proven
    notes := "Not said: when the call returns, so a function that raises more often, or always, satisfies the statement too. Every set of sections, every registry with distinct names, every dict of handlers. The sections are the options with their final texts: ConfigParser, interpolation and int(text) are outside. getLogger is its body for the default logger class (with _fixupParents, Lib/logging/__init__.py:1418-1440). The registry facts are for sections whose qualname is neither empty nor root (then getLogger gives the root; the difftest has it). True and 1 are one value here, the attribute parent of the loggers is not said, and neither is the attribute disabled that a PlaceHolder gets. A run that raises (a section, option, level or handler that is not there, a bad int, no root in keys) is in the mirrored body, with the loggers changed so far, and in the difftest, not in the law. Wrong functions that it excludes: ending the scan for children at the first name without the prefix ('a-b' sorts between 'a' and 'a.c', so 'a.c' would be disabled); taking 'ab' for a child of 'a' (prefix without the dot); disabling the children too; adding the handlers without removing the old ones; setting disabled of a child to 0. Compared with CPython 3.15.2 by difftest/textlibs_loginst.py." },
  { id := "rt-logging-install-handlers", pyFile := "Lib/logging/config.py", pyFns := ["_install_handlers"]
    statement := "_install_handlers(cp, formatters): for an empty option keys an empty dict and no handler. Else one new handler for each name of keys (white space at the ends does not count), in that order: made by the class of its section with the evaluated args and kwargs, () and {} without them, with the name, the level if the option is there, the formatter if the option is there and not empty, and, only for a MemoryHandler with a target that is not empty, the handler of that name as target, which may come later in the list. The dict has under each name the last handler made for it, and no other names."
    source := "Lib/logging/config.py:141-177; Doc/library/logging.config.rst (configuration file format)", status := .proven
    prop := ``Rt.Li.InstallHandlersIs, thm := some ``Rt.Li.installHandlersIs_proven
    notes := "Not said: when the call returns, so a function that raises more often (for a target that comes later, or an empty formatter), or always, satisfies the statement too. Every set of sections and every dict of formatters. eval, _resolve (its own entry rt-logging-resolve-name), the constructors and issubclass are outside functions of the texts and values, so the same text means the same value each time. A constructor has no other effect in the model. What raises (a section, class, formatter or target that is not there, a bad level, an exception of eval or of the class) is in the mirrored body, in its order, and in the difftest, not in the law. Wrong functions that it excludes: setting the target of a handler that is no MemoryHandler; {} for the default of args and () for kwargs; the names with their white space as keys. Compared with CPython 3.15.2 by difftest/textlibs_loginst.py, where a handler whose name came again is out of reach and not compared." }
]

end PyLean.TextLibs
