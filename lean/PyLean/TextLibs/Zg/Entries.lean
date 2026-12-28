import PyLean.Registry
import PyLean.TextLibs.Zg.Sets

/-! Registry entries of Lib/zipfile/_path/glob.py. -/

namespace PyLean.TextLibs

open PyLean.Registry PyLean.TextLibs.Gp PyLean.TextLibs.Zg

namespace Zg

def TranslatorInitBody : Prop := Exact InitSteps initP
theorem translatorInitBody_proven : TranslatorInitBody := init_exact
def TranslateBody : Prop := Exact TranslateSteps translateP ∧ Exact DirsSteps dirsP ∧ Exact ExtendSteps extendP
theorem translateBody_proven : TranslateBody := ⟨translate_exact, dirs_exact, extend_exact⟩
def CoreBody : Prop := Exact CoreSteps coreP ∧ Exact SeparateSteps separateP
theorem coreBody_proven : CoreBody := ⟨core_exact, separate_exact⟩
def ReplaceBody : Prop := Exact ReplaceSteps replaceP
theorem replaceBody_proven : ReplaceBody := replace_exact
def RestrictBody : Prop := ∀ n, Exact (RestrictSteps n) (restrictP n)
theorem restrictBody_proven : RestrictBody := fun n => restrict_exact n
def StarBody : Prop := Exact StarSteps starP ∧ Exact HandleSteps handleP
theorem starBody_proven : StarBody := ⟨star_exact, handle_exact⟩

end Zg

def zgScope : String := "TextLibs/Zg/Body.lean. Every object is a value of any type, and every call and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. A function or method that the body calls is a call: its own body is in its own entry. Limits: the parameters are given (the default of seps is not stated); the globals of the module are those it was imported with; an iterator that does not end is left open; asserts are on (no -O); the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_zipglob.py: scripted objects and globals that log and raise. "

def zgEntries : List Entry := [
  { id := "zipglob-init", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.__init__"]
    statement := "Translator(seps): AssertionError('Invalid separators') if seps is false, or if set(seps) <= set(_default_seps) is false; else self.seps = seps. The sets are made in this order, and not for a false seps. Every exception goes out."
    source := "Lib/zipfile/_path/glob.py:22-24", status := .proven
    prop := ``Zg.TranslatorInitBody, thm := some ``Zg.translatorInitBody_proven
    notes := zgScope },
  { id := "zipglob-translate", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.translate", "Translator.extend", "Translator.match_dirs"]
    statement := "translate(pattern) is self.extend(self.match_dirs(self.translate_core(pattern))), the three methods read in this order and called in the opposite one; match_dirs(pattern) is the text '{pattern}[/]?', and extend(pattern) the text '(?s:{pattern})\\z'. Every exception goes out."
    source := "Lib/zipfile/_path/glob.py:26-49", status := .proven
    prop := ``Zg.TranslateBody, thm := some ``Zg.translateBody_proven
    notes := zgScope },
  { id := "zipglob-core", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.translate_core", "separate"]
    statement := "translate_core(pattern) calls self.restrict_rglob(pattern) first, whose exception goes out, and then gives ''.join(map(self.replace, separate(self.star_not_empty(pattern)))), self.replace being read before star_not_empty is called. separate(pattern) is re.finditer(r'([^\\[]+)|(?P<set>[\\[].*?[\\]])|([\\[][^\\]]*$)', pattern). Every exception goes out."
    source := "Lib/zipfile/_path/glob.py:51-64, 104-113", status := .proven
    prop := ``Zg.CoreBody, thm := some ``Zg.coreBody_proven
    notes := zgScope },
  { id := "zipglob-replace", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.replace"]
    statement := "replace(match): match.group('set') if it is true. Else t = re.escape(match.group(0)), in which '\\*\\*' is replaced by '.*', then '\\*' by '[^{re.escape(self.seps)}]*', then '\\?' by '[^/]', whatever the separators are. All in the order of the text; every exception goes out."
    source := "Lib/zipfile/_path/glob.py:66-75", status := .proven
    prop := ``Zg.ReplaceBody, thm := some ``Zg.replaceBody_proven
    notes := zgScope },
  { id := "zipglob-restrict", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.restrict_rglob"]
    statement := "restrict_rglob(pattern): the segments re.split('[{re.escape(self.seps)}]+', pattern) are met in turn, up to the first with '**' in segment and segment != '**': there ValueError('** must appear alone in a path segment'); without one the result is None. The two tests run in a generator: a StopIteration from them goes out as RuntimeError('generator raised StopIteration'), another exception as it is."
    source := "Lib/zipfile/_path/glob.py:77-89", status := .proven
    prop := ``Zg.RestrictBody, thm := some ``Zg.restrictBody_proven
    notes := zgScope },
  { id := "zipglob-star", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.star_not_empty"]
    statement := "star_not_empty(pattern) is re.sub('[^{re.escape(self.seps)}]+', handle_segment, pattern), and handle_segment(match) gives '?*' if match.group(0) == '*', else match.group(0), which is called once. Every exception goes out."
    source := "Lib/zipfile/_path/glob.py:91-101", status := .proven
    prop := ``Zg.StarBody, thm := some ``Zg.starBody_proven
    notes := zgScope },
  { id := "zipglob-text-law", pyFile := "Lib/zipfile/_path/glob.py", pyFns := ["Translator.translate", "Translator.extend", "Translator.match_dirs", "Translator.translate_core", "Translator.replace", "Translator.restrict_rglob", "Translator.star_not_empty", "separate"]
    statement := "Translator('/').translate(pattern), for a str pattern, raises ValueError('** must appear alone in a path segment') exactly if one of the segments pattern.split('/') contains '**' and is not '**'. Else it is '(?s:' + '/'.join(texts) + '[/]?)\\z' with one text for each segment: '*' alone is '[^/][^/]*', '**' alone is '.*', and in any other segment '*' is '[^/]*', '?' is '[^/]', a '[' with a ']' behind it is copied as it stands, up to the first ']' (so the '!' of '[!a]' too), and another character is re.escape of it, a '[' with no ']' behind it too."
    source := "docstrings at Lib/zipfile/_path/glob.py:27-62, 78-94", status := .proven
    prop := ``Zg.GlobTextS, thm := some ``Zg.globTextS_proven
    notes := "The bodies of the methods run, one in the other (separate and handle_segment do not: they are the functions findT and handleT on texts, their bodies are in zipglob-core and zipglob-star), in the worlds w0, w1, w2 of Zg/Law.lean, where re.escape, re.split, re.sub, re.finditer (for the patterns of this module and the separator '/', the one zipfile.Path.glob uses) and str.replace are functions on texts written in Zg/Text.lean. The difftest compares them, also for patterns with '[', with the module as it is. Which names the expression matches is in rt-zippath-glob. Limit (SetsOk): no set is empty or only '^', and none has a slash, a line feed or a backslash in it; '**' in a set counts as '**' in the segment." }
]

end PyLean.TextLibs
