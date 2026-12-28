import PyLean.Registry
import PyLean.TextLibs.ReTplGrammar

/-! Registry entries for the grammar of replacement templates -/

namespace PyLean.TextLibs

open PyLean.Registry

def reTplEntries : List Entry := [
  { id := "textlibs-re-template-grammar", pyFile := "Lib/re/_parser.py", pyFns := ["parse_template"]
    statement := "For every template (a str, or a bytes-like object, whose items are below 256), number of groups, groupindex and limit of int(): parse_template gives a list exactly if ten rules read the template from the left to its end, and it is then the pieces of these rules joined: for each group the text before it, empty or not, and its number, and a last text, empty or not; texts are str for a str template and bytes for the others. The rules, on the text alone: a character that is no backslash is itself; \\a \\b \\f \\n \\r \\t \\v and the double backslash are one character; a backslash before a character that is no ASCII letter or digit is kept with it; \\0 takes the octal digits after it, at most two; three octal digits, the first not 0, are the character with this number, up to 0o377; one digit, not 0, with no digit after it is a group, and so are two digits that do not make three octal ones with the next character; \\g<digits> is a group with a number of ASCII digits, not longer than the limit of int() and below MAXGROUPS; \\g<name> is the group that groupindex has for an identifier, in ASCII for a bytes template; no group number is above the number of groups. No other function gives lists for the same templates (proven), and for every other template the exception, its text and its position are those of textlibs-re-parser-template, which is a conjunct."
    source := "Lib/re/_parser.py:989-1065", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.TplRules, thm := some ``PyLean.TextLibs.Re.Psr.tplRules_proven
    notes := "The rules (ReTplGrammar.lean, Tpl) do not use the functions of the model that read a template, only the tables of digits and letters, the value of digits, and str.isidentifier of the UnicodeObj model. The conjunct is Re.Psr.TemplateLaw of ReTemplateProps.lean, about parseTemplate, the mirror of the body in ReParse.lean; it is not the law of the same name of ReModuleTpl.lean, which is about re._compile_template and its cache. Assumed: pattern.groups is an int from 0 and pattern.groupindex a dict from str to such ints; a subclass of str or bytes with other methods is outside. Tested against CPython 3.15.2 with compiled patterns (difftest/re_template_diff.py --cases 20000, seeds 1 to 4): lists with the types of their texts, exceptions with text, pattern, position, line and column." },
  { id := "textlibs-re-template-grammar-wrong", pyFile := "Lib/re/_parser.py", pyFns := ["parse_template"]
    statement := "Nine wrong functions do not give the lists of textlibs-re-template-grammar: \\g<...> kept as text; a name never found; groups of one digit only; three octal digits read as a group of two and a character; empty texts left out; the number of groups not looked at; a bad escape kept; names that are not ASCII taken in a bytes template; no limit for the digits of \\g<number>."
    source := "Lib/re/_parser.py:989-1065", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.TplWrong, thm := some ``PyLean.TextLibs.Re.Psr.tplWrong_proven
    notes := "Lean: ReTplGrammar.lean. Eight more are in ReParserWrong.lean, for the law with the exceptions." }
]

end PyLean.TextLibs
