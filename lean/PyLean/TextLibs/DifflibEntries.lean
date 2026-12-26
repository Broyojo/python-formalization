import PyLean.Registry
import PyLean.TextLibs.DifflibSetupLaw
import PyLean.TextLibs.DifflibQuickAny
import PyLean.TextLibs.DifflibWrong2
import PyLean.TextLibs.DifflibWrong3
import PyLean.TextLibs.DifflibWrong4
import PyLean.TextLibs.DifflibWrong5

/-! The registry entries of `Lib/difflib.py` for whole bodies. -/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Difflib

/-- How the exceptions of `__hash__` come out. -/
def difflibHash : String := "An exact TypeError of __hash__ comes out as the dict or the set words it (\"cannot use 'T' as a dict key (...)\", Objects/dictobject.c:2442-2460; \"... as a set element (...)\", Objects/setobject.c:346-359), where str() of it does not raise; a subclass and any other exception come out as they are. "

/-- What the statements about the matches and the ratios leave out. -/
def difflibMatchLimits : String := difflibHash ++ "One exception to that: in the bjunk tests (b[j] in self.bjunk) an element that is a set, or of a subclass of set, and whose __hash__ raises TypeError or any subclass of it is looked up with the hash of its frozenset, and nothing comes out (_PySet_Contains, Objects/setobject.c:2550-2562); another exception of its __hash__ does come out. Limits: a sequence is a list, tuple, str or any object whose iteration, len() and [] agree and raise nothing but the exception of a position past its end, which is any; positions and n are not negative; sequences and a list that the matcher handed out are not changed by others; __hash__ and __eq__ answer the same each time and do not touch the matcher. That the places in b2j increase is how __chain_b fills it. Wrong functions rejected: DifflibWrong2.lean. Difftest difflib.obj and difflib.matcher."

/-- What the statements about the setup of a matcher leave out. -/
def difflibSetupLimits : String := difflibHash ++ "Limits: a sequence is a list, tuple, str or any object whose iteration and len() agree and do not raise, and it does not change while it is held; __hash__ and __eq__ are any functions of their arguments that may raise, but answer the same each time; isjunk, __hash__ and __eq__ do not touch the matcher; isjunk and autojunk enter by their truth, which does not raise. Difftest difflib.matcher: every attribute and the calls of isjunk, after each call."

/-- What the statements about the text diffs leave out. -/
def difflibDiffLimits : String := "Limits: a and b are lists or tuples once they reach the matcher; isinstance goes by the class; n is not negative; __hash__ and __eq__ of a line answer the same each time and change nothing. The theme is a parameter: six strings. Wrong functions rejected: DifflibWrong3.lean. Difftest difflib.gen: outcome and calls made, after each next()."

/-- What the statements about `Differ` and its neighbours leave out. -/
def difflibDeltaLimits : String := "Limits: a and b are lists that nothing changes meanwhile; methods are not overridden; assert runs (no -O); __hash__ and __eq__ of a line answer the same each time and change nothing. Wrong functions rejected: DifflibWrong4.lean. Difftest difflib.differ: outcome and calls made, after each next()."

/-- What the statements about `_fancy_replace` leave out. -/
def difflibFancyLimits : String := "Limits: a and b are lists that nothing changes meanwhile, of str (no subclass) with fewer than 2**52 characters, which is more than fit in memory; methods are not overridden; assert runs (no -O); charjunk and linejunk do not touch the matchers, and their answers go by their truth, which does not raise. Wrong functions rejected: DifflibWrong5.lean. Difftest difflib.fancy: outcome and calls of the filters, after each next()."

def difflibEntries : List Entry := [
  { id := "textlibs-difflib-chain-b-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__chain_b"]
    statement := "__chain_b, whole body, for any elements, any matcher and any isjunk with a state: the outcome and every attribute it leaves. A raising __hash__ or __eq__ leaves b2j as far as it got and the old bjunk and bpopular; a raising isjunk leaves b2j whole, bjunk as far as it got and the old bpopular; else junk leaves b2j, and with autojunk and n >= 200 so does each other element on more than n // 100 + 1 places. b = None is a TypeError and an empty b2j."
    source := "Lib/difflib.py:267-304", status := .proven
    prop := ``ChainBody, thm := some ``chainBody_proven
    notes := "Mirror chainM in DifflibSetup.lean; chain_unique: no other function satisfies it. Wrong functions rejected: wrongChain in DifflibWrong.lean. " ++ difflibSetupLimits },
  { id := "textlibs-difflib-chain-b-table", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__chain_b"]
    statement := "The loop that fills b2j, for lawful elements p followed by anything: the table of each distinct element of p with its increasing places. If the next element has no hash (a TypeError of __hash__ in the words of the dict), or its comparison with the first key of the same hash that is not settled before raises, that table is what stays and the exception comes out."
    source := "Lib/difflib.py:278-283; comment at :251-265", status := .proven
    prop := ``TableLaw, thm := some ``tableLaw_proven },
  { id := "textlibs-difflib-chain-b-law", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__chain_b"]
    statement := "__chain_b on lawful elements: b2j is the places of each distinct element that is neither junk nor popular, bjunk the junk ones, bpopular the popular ones that are not junk, in closed form; isjunk is called once with the first of each group of equal elements, in order; an isjunk that raises leaves the whole table and the junk found before."
    source := "Lib/difflib.py:267-304; comments at :145-178 and :251-265", status := .proven
    prop := ``ChainLaw, thm := some ``chainLaw_proven
    notes := "Lawful is what a dict asks of its keys: __hash__ and __eq__ answer, __eq__ is an equivalence that identity implies, equal elements have equal hashes." },
  { id := "textlibs-difflib-set-seq1-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.set_seq1"]
    statement := "set_seq1, for any matcher: the object already held changes nothing; any other becomes a, clears matching_blocks and opcodes, and leaves b, b2j, bjunk, bpopular and fullbcount."
    source := "Lib/difflib.py:197-221", status := .proven
    prop := ``SetSeq1Body, thm := some ``setSeq1Body_proven
    notes := "setSeq1_unique: no other function satisfies it. Wrong functions rejected: wrongSetSeq1 in DifflibWrong.lean. " ++ difflibSetupLimits },
  { id := "textlibs-difflib-set-seq2-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.set_seq2"]
    statement := "set_seq2, for any matcher: the object already held changes nothing; any other becomes b, clears matching_blocks, opcodes and fullbcount, and goes through __chain_b, with the whole state after each failure of __hash__, __eq__ or isjunk."
    source := "Lib/difflib.py:223-249", status := .proven
    prop := ``SetSeq2Body, thm := some ``setSeq2Body_proven
    notes := "chained is __chain_b as in textlibs-difflib-chain-b-body. setSeq2_unique: no other function satisfies it. Wrong functions rejected: wrongSetSeq2 in DifflibWrong.lean. " ++ difflibSetupLimits },
  { id := "textlibs-difflib-set-seqs-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.set_seqs"]
    statement := "set_seqs, for any matcher and each of the four cases of 'is': the whole state it leaves. The new a is there even when __chain_b raises on b."
    source := "Lib/difflib.py:185-195", status := .proven
    prop := ``SetSeqsBody, thm := some ``setSeqsBody_proven
    notes := "setSeqs_unique: no other function satisfies it. Wrong functions rejected: wrongSetSeqs in DifflibWrong.lean. " ++ difflibSetupLimits },
  { id := "textlibs-difflib-init-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__init__"]
    statement := "SequenceMatcher.__init__, for every argument, given or left out: isjunk=None, a='', b='', autojunk=True are the defaults; every attribute it leaves, and the exception of __chain_b. a or b None is taken for the object already held: no exception, and for b no b2j, bjunk, bpopular or fullbcount."
    source := "Lib/difflib.py:121-183", status := .proven
    prop := ``InitBody, thm := some ``initBody_proven
    notes := "init_unique: no other function satisfies it. Wrong functions rejected: wrongInit in DifflibWrong.lean. " ++ difflibSetupLimits },
  { id := "textlibs-difflib-find-longest-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.find_longest_match"]
    statement := "find_longest_match, whole body, for any elements and any matcher: the first a[i] whose lookup in b2j raises decides; else the longest run of the table in the box, first in a, then first in b, or (alo, blo, 0); then left and right over elements not in bjunk, then left and right over those in it, each as far as == holds in the box; in those tests a b[j] that is a set and whose __hash__ raises TypeError or a subclass of it is looked up in bjunk as its frozenset; the first condition that raises comes out, a position past the end of a or b with the IndexError of that sequence. alo and blo left out are 0; ahi and bhi left out or None are the lengths."
    source := "Lib/difflib.py:306-420", status := .proven
    prop := ``FindBody, thm := some ``findBody_proven
    notes := "find_unique: no other function satisfies it. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-find-longest-doc", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.find_longest_match"]
    statement := "The docstring and comments of find_longest_match on lawful elements, with junk and popular elements, in terms of a and b alone: the longest matching block of the box with no junk and no popular element, first in a and then first in b; grown over matching elements that are not junk, popular ones included; then over matching junk."
    source := "Lib/difflib.py:307-350 and :391-410", status := .proven
    prop := ``FindDoc, thm := some ``findDoc_proven
    notes := "SetUp is the matcher that __chain_b leaves (textlibs-difflib-chain-b-law). " ++ difflibMatchLimits },
  { id := "textlibs-difflib-blocks-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_matching_blocks"]
    statement := "get_matching_blocks, whole body, for any elements and any matcher: the cached list as it is; else the block of find_longest_match on the whole, and those of the parts before and after it, in order, blocks that touch joined, then (len(a), len(b), 0), all cached. An exception comes out, that of a part on the right before one on the left, and nothing is cached. The loop ends for any elements."
    source := "Lib/difflib.py:422-491", status := .proven
    prop := ``BlocksBody, thm := some ``blocksBody_proven
    notes := "blocks_unique: no other function satisfies it. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-opcodes-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_opcodes"]
    statement := "get_opcodes, whole body, for any matcher: the cached list as it is; else, for each block of get_matching_blocks, the replace, delete or insert since the end of the block before, then the equal block unless it is empty; cached. When get_matching_blocks raises, the exception comes out and an empty list stays in the cache."
    source := "Lib/difflib.py:493-546", status := .proven
    prop := ``OpcodesBody, thm := some ``opcodesBody_proven
    notes := "opcodes_unique: no other function satisfies it. The empty list in the cache is refuted as a defect in textlibs-difflib-get-opcodes-empty-cache. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-grouped-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_grouped_opcodes"]
    statement := "get_grouped_opcodes(n=3), by what each next() does: the first runs get_opcodes, whose exception comes out there and finishes the generator; an equal opcode at an end is trimmed to n lines, in the cached list too; [('equal', 0, 1, 0, 1)] stands for no opcodes; the list is cut in each equal opcode of more than 2n lines, n lines to each side; a last group of one equal opcode is not yielded."
    source := "Lib/difflib.py:548-596", status := .proven
    prop := ``GroupedBody, thm := some ``groupedBody_proven
    notes := "grouped_unique: no other generator satisfies it. The trimmed cache is refuted as a defect in textlibs-difflib-grouped-cache. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-ratio-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.ratio"]
    statement := "ratio, for any matcher: _calculate_ratio of the sum of the sizes of get_matching_blocks and of both lengths, a float; the blocks are cached; the exception of get_matching_blocks comes out."
    source := "Lib/difflib.py:598-621", status := .proven
    prop := ``RatioBody, thm := some ``ratioBody_proven
    notes := "ratio_unique: no other function satisfies it. _calculate_ratio is textlibs-difflib-calculate-ratio. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-ratio-ends", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.ratio"]
    statement := "ratio() is 1.0 for sequences that are equal element by element, two empty ones included, and 0.0 for sequences with no equal elements, for lawful elements, any isjunk and any autojunk."
    source := "Lib/difflib.py:601-604", status := .proven
    prop := ``RatioEnds, thm := some ``ratioEnds_proven
    notes := "For fewer than 2**53 elements, which is more than fit in memory. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-quick-ratio-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.quick_ratio"]
    statement := "quick_ratio: _calculate_ratio of the size of the intersection of a and b as multisets and of both lengths. The counts in fullbcount are used when they are there, else those of b are made and stay. An element of a that fails: its exception, the counts stay. An element of b that fails: its exception, and the counts of the elements before it stay, so the next call raises nothing and gives the ratio for that part of b."
    source := "Lib/difflib.py:623-650", status := .proven
    prop := ``QuickBody, thm := some ``quickBody_proven
    notes := "In closed form for lawful elements: hashable, == an equivalence, so equal to themselves; up to the first that fails. Any elements: textlibs-difflib-quick-ratio-any. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-quick-ratio-any", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.quick_ratio"]
    statement := "quick_ratio, whole body, for any elements and any matcher, step by step: without fullbcount each element of b gets the count that get finds plus 1, and the counts stay, those so far when a lookup raises; then each element of a takes one from what avail has for it, else from its count, else from 0, and is a match when that was more than 0; the first lookup that raises decides; else _calculate_ratio of the matches and both lengths."
    source := "Lib/difflib.py:623-650", status := .proven
    prop := ``QuickAny, thm := some ``quickAny_proven
    notes := "quickAny_unique: no other function satisfies it. Wrong functions rejected: wrongQuickAny in DifflibWrong2.lean. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-quick-ratio-keys", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.quick_ratio"]
    statement := "quick_ratio in closed form for hashable elements that need not equal themselves, such as float('nan'): twice the size of the intersection of a and b as multisets of dict keys, where x is y or x == y with equal hashes makes one key, over both lengths. So one NaN object in both sequences is a match, and two NaN objects are none."
    source := "Lib/difflib.py:623-650", status := .proven
    prop := ``QuickKeys, thm := some ``quickKeys_proven
    notes := "The elements need only be sorted into classes by 'is or =='. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-real-quick-ratio-body", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.real_quick_ratio"]
    statement := "real_quick_ratio, for any matcher: 2 * min(la, lb) / (la + lb) rounded once to a float, 1.0 for two empty sequences; the matcher does not change."
    source := "Lib/difflib.py:652-662", status := .proven
    prop := ``Wrong.RealQuickBody, thm := some ``Wrong.realQuickBody_proven
    notes := "For fewer than 2**53 elements, which is more than fit in memory. " ++ difflibMatchLimits },
  { id := "textlibs-difflib-ratio-order", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.ratio", "SequenceMatcher.quick_ratio", "SequenceMatcher.real_quick_ratio"]
    statement := "On a new matcher over lawful elements, 0.0 <= ratio() <= quick_ratio() <= real_quick_ratio() <= 1.0 as floats, and all three are 1.0 for two empty sequences."
    source := "Lib/difflib.py:624-628 and :653-657", status := .proven
    prop := ``RatioOrder, thm := some ``ratioOrder_proven
    notes := difflibMatchLimits },
  { id := "textlibs-difflib-check-types-body", pyFile := "Lib/difflib.py", pyFns := ["_check_types"]
    statement := "_check_types, whole body, for any objects: the truth test and [0] of a, then of b, an exception of either coming out; a first line that is no str is a TypeError with its type name and repr(); then a str for a, a str for b, and each argument that is no str, in order, with its text. repr() may raise in place of the TypeError."
    source := "Lib/difflib.py:1271-1292", status := .proven
    prop := ``CheckTypesBody, thm := some ``checkTypesBody_proven
    notes := "checkTypes_unique: no other function satisfies it. " ++ difflibDiffLimits },
  { id := "textlibs-difflib-unified-diff-body", pyFile := "Lib/difflib.py", pyFns := ["unified_diff"]
    statement := "unified_diff, by what each next() does, for any arguments, given or left out: nothing runs before the first; then color, can_colorize only when color is true, the theme, _check_types and the matcher; the two header lines before the first hunk only, each with a tab and the date when that is not empty; for each group '@@ -r1 +r2 @@' and its lines, '-' before '+' in a replace, in the colors of the theme. What format() of a line runs or raises comes at its line."
    source := "Lib/difflib.py:1101-1176", status := .proven
    prop := ``UnifiedBody, thm := some ``unifiedBody_proven
    notes := "unified_unique: no other generator satisfies it. The groups are textlibs-difflib-grouped-body, the ranges _format_range_unified. " ++ difflibDiffLimits },
  { id := "textlibs-difflib-context-diff-body", pyFile := "Lib/difflib.py", pyFns := ["context_diff"]
    statement := "context_diff, by what each next() does, for any arguments, given or left out: _check_types and the matcher at the first; the two header lines before the first hunk only; for each group the row of stars, '*** r1 ****' and the lines of a if a line was replaced or deleted, '--- r2 ----' and the lines of b if one was replaced or inserted, with the prefix of each tag. What prefix + line runs or raises comes at its line."
    source := "Lib/difflib.py:1195-1269", status := .proven
    prop := ``ContextBody, thm := some ``contextBody_proven
    notes := "context_unique: no other generator satisfies it. The groups are textlibs-difflib-grouped-body, the ranges _format_range_context. " ++ difflibDiffLimits },
  { id := "textlibs-difflib-plain-diffs", pyFile := "Lib/difflib.py", pyFns := ["unified_diff", "context_diff"]
    statement := "For lists of str, str arguments and no color, unified_diff and context_diff raise nothing and yield the lines of the models unifiedDiff and contextDiff; there is none exactly when the two lists are equal, popular lines included."
    source := "docstrings of unified_diff and context_diff", status := .proven
    prop := ``PlainDiffs, thm := some ``plainDiffs_proven
    notes := "It carries what the entries hunk-sides and context-sides say of a hunk over to the generators." },
  { id := "textlibs-difflib-dump-body", pyFile := "Lib/difflib.py", pyFns := ["Differ._dump"]
    statement := "Differ._dump, by what each next() does, for any tag, any lines and any range: tag, a space and str() of the line, one line for each place in order; an exception of str() comes out at its line; a place past the end is an IndexError there, after the lines before it."
    source := "Lib/difflib.py:877-880", status := .proven
    prop := ``DumpBody, thm := some ``dumpBody_proven
    notes := "dump_unique: no other generator satisfies it. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-plain-replace-body", pyFile := "Lib/difflib.py", pyFns := ["Differ._plain_replace"]
    statement := "Differ._plain_replace, by what each next() does: AssertionError at the first unless both ranges have lines; else all lines of the shorter range and then those of the other, those of a first when they are as long, '- ' for a and '+ ' for b."
    source := "Lib/difflib.py:882-894", status := .proven
    prop := ``PlainBody, thm := some ``plainBody_proven
    notes := "plain_unique: no other generator satisfies it. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-fancy-helper-body", pyFile := "Lib/difflib.py", pyFns := ["Differ._fancy_helper"]
    statement := "Differ._fancy_helper, by what each next() does, in each case of empty ranges: nothing for two; the lines of the one that has some, '- ' for a and '+ ' for b; for two that have some, the shorter first, a when they are as long."
    source := "Lib/difflib.py:990-1000", status := .proven
    prop := ``HelperBody, thm := some ``helperBody_proven
    notes := "helper_unique: no other generator satisfies it. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-qformat-body", pyFile := "Lib/difflib.py", pyFns := ["Differ._qformat"]
    statement := "Differ._qformat, for any str aline, bline, atags and btags: '- ' + aline, then '? ', the tags of a and a line end unless no tag is left, and the same for b with '+ '. The tags go as far as the line, a space among them under white space of the line is that white space, and white space at their end is cut."
    source := "Lib/difflib.py:1002-1027", status := .proven
    prop := ``QformatBody, thm := some ``qformatBody_proven
    notes := "qformat_unique: no other function satisfies it. All four arguments are str, for which nothing can raise. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-is-line-junk-body", pyFile := "Lib/difflib.py", pyFns := ["IS_LINE_JUNK"]
    statement := "IS_LINE_JUNK, for any line and any pat: without pat, or None, whether line.strip() is '' or '#', a TypeError with its type when that is no str; with pat, which alone is called, whether pat(line) is any object but None. An exception of strip() or of pat comes out."
    source := "Lib/difflib.py:1046-1065", status := .proven
    prop := ``LineJunkBody, thm := some ``lineJunkBody_proven
    notes := "lineJunk_unique: no other function satisfies it. What strip() leaves of a str line is textlibs-difflib-is-line-junk. An object of a str subclass from strip() goes by its text. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-compare-body", pyFile := "Lib/difflib.py", pyFns := ["Differ.compare"]
    statement := "Differ.compare, by what each next() does, for any lines and any linejunk with a state: the first fills SequenceMatcher(linejunk, a, b) and runs get_opcodes, whose exceptions come out there; then, for each opcode in order, what _fancy_replace yields on a replace, '- ' lines of a on a delete, '+ ' lines of b on an insert, '  ' lines of a on an equal, each through str(), each exception at its line."
    source := "Lib/difflib.py:836-875", status := .proven
    prop := ``CompareBody, thm := some ``compareBody_proven
    notes := "compare_unique: no other generator satisfies it. _fancy_replace is any generator here, which the difftest scripts in a subclass; its own body is textlibs-difflib-fancy-replace-body, and textlibs-difflib-compare-text has it in place. The matcher is that of textlibs-difflib-init-body, the opcodes those of textlibs-difflib-opcodes-body. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-ndiff-body", pyFile := "Lib/difflib.py", pyFns := ["ndiff"]
    statement := "ndiff(a, b, linejunk, charjunk) is Differ(linejunk, charjunk).compare(a, b) at each next(), with each filter in its place: linejunk left out is None, charjunk left out takes a space and a tab alone, and charjunk=None is no filter."
    source := "Lib/difflib.py:1324-1359", status := .proven
    prop := ``NdiffBody, thm := some ``ndiffBody_proven
    notes := "ndiff_unique: no other generator satisfies it. charjunk reaches only _fancy_replace, which is any generator that depends on it; textlibs-difflib-ndiff-text has its own body in place. " ++ difflibDeltaLimits },
  { id := "textlibs-difflib-fancy-replace-body", pyFile := "Lib/difflib.py", pyFns := ["Differ._fancy_replace"]
    statement := "Differ._fancy_replace, by what each next() does, for any str lines, any ranges and any charjunk with a state. For each b[j] in turn charjunk is asked about its characters, unless b[j] is the object asked about last, and its exception comes out there, after the lines yielded before. The window is a[i] for i from 10 before to 10 after alo + (j - blo), not before the first line still to come; an empty one ends the search, and a place past the end of a or b is an IndexError. With no ratio() in it above 0.74999 nothing is yielded for this j. Else the first i of the highest ratio() is taken: the lines before a[i] and b[j] come out as _fancy_helper gives them, then '  ' + line for equal texts, or the lines of _qformat with ^ - + and space for each opcode, and the search goes on after both. The lines left at the end come out as _fancy_helper gives them."
    source := "Lib/difflib.py:896-988", status := .proven
    prop := ``FancyBody, thm := some ``fancyBody_proven
    notes := "Mirror fancyM in DifflibFancy.lean, with the three ratio tests in their order and one cruncher with its caches; fancy_unique: no other generator satisfies the statement, in which only ratio() is left, because the other two are upper bounds of it. " ++ difflibFancyLimits },
  { id := "textlibs-difflib-compare-text", pyFile := "Lib/difflib.py", pyFns := ["Differ.compare"]
    statement := "Differ(linejunk, charjunk).compare(a, b) for any str lines and any filters with a state, by what each next() does, with nothing left open: textlibs-difflib-compare-body with _fancy_replace as textlibs-difflib-fancy-replace-body states it."
    source := "Lib/difflib.py:836-988", status := .proven
    prop := ``CompareText, thm := some ``compareText_proven
    notes := "compareText_unique: no other generator satisfies it. " ++ difflibFancyLimits },
  { id := "textlibs-difflib-ndiff-text", pyFile := "Lib/difflib.py", pyFns := ["ndiff"]
    statement := "ndiff(a, b, linejunk, charjunk) for any str lines and any filters with a state, given or left out, by what each next() does, with nothing left open: compare as textlibs-difflib-compare-text states it, linejunk left out being None and charjunk left out taking a space and a tab alone."
    source := "Lib/difflib.py:1324-1359", status := .proven
    prop := ``NdiffText, thm := some ``ndiffText_proven
    notes := "ndiffText_unique: no other generator satisfies it. " ++ difflibFancyLimits },
  { id := "textlibs-difflib-restore-body", pyFile := "Lib/difflib.py", pyFns := ["restore"]
    statement := "restore(delta, which), by what each next() does, for any delta, lines and which: the first runs int(which), whose exception comes out except a KeyError; for 1 or 2 it then runs iter(delta) and yields line[2:] of each line whose line[:2] is two spaces or the tag '- ' or '+ ', drops every other line, and lets the exceptions of the delta and of the slices out where they come; for any other number, and for that KeyError, ValueError with repr(which)."
    source := "Lib/difflib.py:2075-2105", status := .proven
    prop := ``RestoreBody, thm := some ``restoreBody_proven
    notes := "restore_unique: no other generator satisfies it. line[:2] compares as the str it is, or equals neither prefix. repr(which) supposes that which is no tuple. " ++ difflibDeltaLimits }
]

end PyLean.TextLibs
