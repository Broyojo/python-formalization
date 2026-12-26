import PyLean.Registry
import PyLean.TextLibs.ReAnyWrong

/-! Registry entries of `re.Scanner` and `re.PatternError`: the bodies over any objects (ReAny*.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry PyLean.TextLibs.ReAny

namespace ReAny

def PatternErrorBody : Prop := PeInitIs peInitP
theorem patternErrorBody_proven : PatternErrorBody := peInit_is
def ScannerInitBody : Prop := InitIs scannerInitP
theorem scannerInitBody_proven : ScannerInitBody := init_is
def ScannerScanBody : Prop := ScanIs scanP
theorem scannerScanBody_proven : ScannerScanBody := scan_is

end ReAny

def reAnyScope : String := "ReAnyObj.lean, ReAnyWrong.lean. Every object is a value of any type, and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). The statement leaves one function (the _unique theorem). Limits: the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_re_any.py: scripted objects that log and raise, and real phrases and texts with scripted actions."

def reAnyEntries : List Entry := [
  { id := "textlibs-re-pattern-error-any", pyFile := "Lib/re/_constants.py", pyFns := ["PatternError.__init__"]
    statement := "PatternError.__init__(self, msg, pattern, pos) stores msg, pattern and pos as they came, in this order. If pattern or pos is None, lineno and then colno are None and super().__init__ gets msg itself. Else the text is 'msg at position pos'; lineno is pattern.count(newline, 0, pos) + 1 and colno is pos - pattern.rfind(newline, 0, pos), with a str newline when pattern is a str and a bytes one for anything else; when the newline is anywhere in pattern, ' (line lineno, column colno)' follows, from the attributes read back; super().__init__ gets the text last. An exception of any step goes out, and what was stored before it stays."
    source := "Lib/re/_constants.py:37-53", status := .proven
    prop := ``ReAny.PatternErrorBody, thm := some ``ReAny.patternErrorBody_proven
    notes := reAnyScope ++ " Wrong functions refuted: never a line in the text, the line by the newlines before the position only, a column that does not start again, a position without a pattern in the text, lineno and colno left unset." },
  { id := "textlibs-re-pattern-error-text", pyFile := "Lib/re/_constants.py", pyFns := ["PatternError.__init__"]
    statement := "For a str msg, a str or bytes pattern and an int position, negative and past the end included, at every int/str digit limit: with t = pattern[:pos] and j the index of its last newline (-1 without one), lineno is 1 and the newlines in t, colno is pos - j, and the text given to super().__init__ is 'msg at position pos', with ' (line lineno, column colno)' exactly when the pattern has a newline; the five attributes are msg, pattern, pos, lineno, colno. Without a pattern or a position the text is msg, and lineno and colno are None."
    source := "PatternError docstring, Lib/re/_constants.py:24-33; Doc/library/re.rst, PatternError", status := .proven
    prop := ``ReAny.PeText, thm := some ``ReAny.peText_proven
    notes := "ReAnyLaw.lean. Hypotheses: PeOps and Plain say that the operations on None, str, bytes, int and bool are those of the built-in types and that self has plain attributes. Type invariants: len(pattern) <= PY_SSIZE_T_MAX, |pos| <= 2**64, which holds for every position in a pattern; a longer one can meet the digit limit, which textlibs-re-pattern-error-any has." },
  { id := "textlibs-re-scanner-init-any", pyFile := "Lib/re/__init__.py", pyFns := ["Scanner.__init__"]
    statement := "Scanner.__init__(self, lexicon, flags): a RegexFlag is replaced by its value; self.lexicon is the lexicon as it came, stored before it is looked at; then for each item in turn: it must unpack into two, _parser.parse(phrase, flags) runs, and a phrase with a group is ValueError('Cannot use capturing groups in re.Scanner'); nothing is asked of the action. Then the compiler gets the state with these flags and the widths of the groups, and one BRANCH over the phrases in order, the i-th in group i; its result is self.scanner. An exception of any step goes out, with self.scanner not stored."
    source := "Lib/re/__init__.py:395-413", status := .proven
    prop := ``ReAny.ScannerInitBody, thm := some ``ReAny.scannerInitBody_proven
    notes := reAnyScope ++ " _parser.parse and _compiler.compile are operations of the world here; their models are ReParse.lean and ReCompile.lean. An iterator that does not end is left open after n passes. The flags of the whole pattern do not go through fix_flags: textlibs-re-scanner-agrees-compile. Wrong functions refuted: flags not used, groups allowed, phrases reversed, all in group 1, lexicon not stored, RegexFlag not replaced." },
  { id := "textlibs-re-scanner-init-text", pyFile := "Lib/re/__init__.py", pyFns := ["Scanner.__init__"]
    statement := "For a list of pairs with str or bytes phrases, mixed or not, and any non-negative flags as an int or a RegexFlag: self.lexicon is the list, and self.scanner is the pattern of scannerPat, the code of the BRANCH over the phrases, each parsed on its own with these flags; or the first exception of a phrase that does not parse, has a group or does not compile goes out and no scanner is stored."
    source := "Lib/re/__init__.py:395-413", status := .proven
    prop := ``ReAny.InitText, thm := some ``ReAny.initText_proven
    notes := "ReAnyLaw.lean; parse, combine and scannerPat are in ReParse.lean and ReApi.lean, tested in difftest/textlibs_diff.py and difftest/textlibs_re_any.py. Limit: fewer than MAXGROUPS = 1073741823 phrases; textlibs-re-scanner-init-any has the PatternError('too many groups')." },
  { id := "textlibs-re-scanner-scan-any", pyFile := "Lib/re/__init__.py", pyFns := ["Scanner.scan"]
    statement := "Scanner.scan(self, string): self.scanner.scanner(string).prefixmatch is made once and called for each match. The loop ends when it gives something false, or at a match whose end equals the end of the one before (0 at first). Otherwise the action is self.lexicon[m.lastindex - 1][1], with self.lexicon read again each time; a callable one is replaced by the value of action(self, m.group()), with self.match = m stored before; the result is appended unless it is None. The value is the list and string[i:] from the last end. An exception of any step, that of an action included, goes out."
    source := "Lib/re/__init__.py:414-433", status := .proven
    prop := ``ReAny.ScannerScanBody, thm := some ``ReAny.scannerScanBody_proven
    notes := reAnyScope ++ " An action that changes self.lexicon or scans again is a call that changes the state. A scanner that never ends is left open after n passes. Wrong functions refuted: nothing found, an empty match does not end the scan, None kept, the action given the match instead of its text, self.match not stored, lastindex used without - 1." },
  { id := "textlibs-re-scanner-scan-text", pyFile := "Lib/re/__init__.py", pyFns := ["Scanner.scan"]
    statement := "For any matches ms that the pattern gives in the text t, and actions that are None, a value or a function that can raise and keeps state: the results are those of the phrases lastindex of the matches, in order and without the None ones, up to the first match with the same end as the one before; the rest is t from the last end; an exception of an action goes out, with the state as it left it."
    source := "Lib/re/__init__.py:414-433", status := .proven
    prop := ``ReAny.ScanText, thm := some ``ReAny.scanText_proven
    notes := "ReAnyLaw.lean. Hypothesis: each match has a lastindex in the lexicon, an invariant of the pattern of Scanner.__init__, whose alternatives are its groups." }
]

end PyLean.TextLibs
