import PyLean.Registry
import PyLean.TextLibs.Fc.Wrong

/-! Registry entries of Lib/filecmp.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Fc

def Files : Prop := ∀ (U O : Type) (W : World U O), (Only (ClearSteps W) fun _ => clearCache W) ∧ (Only (CmpSteps W) fun a => cmp W a.1 a.2.1 a.2.2) ∧ Only (SigSteps W) (sig W) ∧
  (∀ n, Only (DoCmpSteps W n) fun a => doCmp W n a.1 a.2) ∧ ∀ n p q s R, BothSteps W n p q s R ↔ R = readBoth W n p q s
theorem files_proven : Files := fun _ _ W => ⟨clear_only W, cmp_only W, sig_only W, doCmp_only W, both_iff W⟩
def Phases : Prop := ∀ (U O : Type) (W : World U O), (Only (InitSteps W) fun a => init W a.self a.a a.b a.ignore a.hide a.shallow) ∧ Only (Phase0Steps W) (phase0 W) ∧
  (∀ n, Only (Phase2Steps W n) (phase2 W n)) ∧ Only (Phase3Steps W) (phase3 W) ∧ (∀ n, Only (Phase4Steps W n) (phase4 W n)) ∧ (∀ n, Only (ClosureSteps W n) (phase4Closure W n)) ∧
  Only (GetSteps W) fun a => getAttr W a.1 a.2
theorem phases_proven : Phases := fun _ _ W => ⟨init_only W, phase0_only W, phase2_only W, phase3_only W, phase4_only W, closure_only W, get_only W⟩
def Reports : Prop := ∀ (U O : Type) (W : World U O), Only (ReportSteps W) (report W) ∧ (∀ n, Only (PartsSteps W n "_.report()") (reportSubs W n "_.report()")) ∧
  (∀ n, Only (PartsSteps W n "_.report_full_closure()") (reportSubs W n "_.report_full_closure()")) ∧ Only (DemoSteps W) fun _ => demo W
theorem reports_proven : Reports := fun _ _ W => ⟨report_only W, fun n => parts_only W n _, fun n => parts_only W n _, demo_only W⟩
def Compares : Prop := ∀ (U O : Type) (W : World U O), (∀ n, Only (CmpfilesSteps W n) fun a => cmpfiles W n a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (Only (Cmp_Steps W) fun a => cmp_ W a.1 a.2.1 a.2.2) ∧
  ∀ n, Only (FilterSteps W n) fun a => filter_ W n a.1 a.2
theorem compares_proven : Compares := fun _ _ W => ⟨cmpfiles_only W, cmp__only W, filter_only W⟩
/-- `phase1` in every world, and its three lists for names with different keys -/
def Common : Prop := (∀ (U O : Type) (W : World U O) (n : Nat), Only (Phase1Steps W n) (phase1 W n)) ∧ Phase1Law
theorem common_proven : Common := ⟨fun _ _ W n => phase1_only W n, phase1_law⟩
end Fc

def fcScope : String := "TextLibs/Fc/Body.lean, Spec.lean, in the world of TextLibs/Tb/World.lean. Everything outside a body is any world: each attribute, call, operator and truth value is a step that can give any object, raise any exception and change everything, also the files, the directories and the attributes of self. A step is named by the text of the call and has its arguments in order. Another function of the module that is called is such a step, and what it does is in its own entry. Only says that the body fulfils the statement and that no function with another outcome does. If a step raises, that is the outcome, and nothing follows, unless the statement says more. Limits: the binding of arguments to parameters, MemoryError and RecursionError in the body itself, __context__ of what is raised, signals. Each loop has a bound on its passes, beyond which the statement says nothing. Wrong.lean refutes at least three other functions for each (one for clear_cache, which is one call). Difftest difftest/textlibs_filecmp.py runs the real body with fakes that write each step to a log. "

def fcEntries : List Entry := [
  { id := "fc-files", pyFile := "Lib/filecmp.py", pyFns := ["clear_cache", "cmp", "_sig", "_do_cmp"]
    statement := "clear_cache clears _cache and gives None. cmp takes _sig(os.stat(f)) of both files first. It gives False if one has a type (item 0) other than S_IFREG, the first being asked first; True if shallow is true and the signatures are equal; False if the sizes (item 1) differ. Else it gives what _cache has for (f1, f2, s1, s2), if that is not None; else it gives _do_cmp(f1, f2), after the cache is cleared if it has more than 100 outcomes and the outcome is stored in it. _sig gives (S_IFMT(st_mode), st_size, st_mtime), read in this order. _do_cmp opens the first file and then the second for reading bytes, and reads blocks of 8192 bytes from both by turns: False at the first pair of blocks that differ, True at a pair of empty ones. Each file that is entered is left again, the second first, also after an exception; if __exit__ then gives something true, the exception is dropped and _do_cmp gives None."
    source := "Lib/filecmp.py:26-84", status := .proven
    prop := ``Fc.Files, thm := some ``Fc.files_proven
    notes := fcScope ++ "That _do_cmp compares blocks as read gives, so that two files whose reads give blocks of different lengths differ, is what the statement says; for regular files read gives full blocks." },
  { id := "fc-dircmp-phases", pyFile := "Lib/filecmp.py", pyFns := ["dircmp.__init__", "dircmp.phase0", "dircmp.phase2", "dircmp.phase3", "dircmp.phase4", "dircmp.phase4_closure", "dircmp.__getattr__"]
    statement := "__init__ stores left, right, hide, ignore and shallow in this order; hide is ['.', '..'] if it is None and ignore is DEFAULT_IGNORES (eight names) if it is None. phase0 stores in left_list, and then in right_list, _filter(os.listdir(directory), hide + ignore), and then sorts both. phase2 makes three new lists and puts each name of common into one: into common_funny if os.stat of one of the two paths raises OSError or ValueError (the second path is asked also if the first has failed), if the types differ, or if the type is neither directory nor regular file; else into common_dirs or common_files. Another exception goes out. phase3 stores the three items of cmpfiles(left, right, common_files, shallow) in same_files, diff_files and funny_files. phase4 makes subdirs a new dict and puts into it, for each name x of common_dirs, an object of the class of self for the two joined paths with the same ignore, hide and shallow. phase4_closure calls phase4 and then phase4_closure of each value of subdirs. __getattr__ runs phase4 for subdirs, phase3 for the three lists of files, phase2 for common_dirs, common_files and common_funny, phase1 for common, left_only and right_only, phase0 for left_list and right_list, and gives the attribute as it is read afterwards; AttributeError with the name for every other name."
    source := "Lib/filecmp.py:127-146, 155-211, 250-260", status := .proven
    prop := ``Fc.Phases, thm := some ``Fc.phases_proven
    notes := fcScope ++ "The phases that __getattr__ runs are those of dircmp, not of a subclass, as methodmap has the functions; a subclass with another methodmap is out of scope. A new list is a value here, so that the three lists of phase2, and that of hide, are different objects is not in the statement; DEFAULT_IGNORES has its value in the source, not what a program has put into the list since." },
  { id := "fc-phase1", pyFile := "Lib/filecmp.py", pyFns := ["dircmp.phase1"]
    statement := "phase1 first reads self.left_list, makes an iterator of it, reads self.left_list again and makes a second iterator. By turns, it takes a name from the first, calls os.path.normcase of it, and takes a name from the second, until one of them ends, the first being asked first: the outcome of normcase is a key and the name from the second its value. A key that comes again keeps its place and gets the new value. Then it does the same with self.right_list. Last it stores three new lists, in this order: common, the values of the keys of the left side that the right side has; left_only, the values of those that it has not; right_only, the values of the keys of the right side that the left side has not; each in the order of the keys. An exception of a read (which also runs phase0, if the lists are not there yet), of an iterator, of normcase or of a store goes out, and what was stored before it stays. If normcase gives different keys for the names of each side, as the identity of posix does for the names in a directory, common are the names of left_list, in its spelling, whose key occurs on the right side, and so on."
    source := "Lib/filecmp.py:148-153", status := .proven
    prop := ``Fc.Common, thm := some ``Fc.common_proven
    notes := fcScope ++ "A key is a str or a bytes, or another object whose hash and == run nothing and tell it from every other key; a key without a hash is out of scope. That os.path.normcase is looked up before the lists are read is not in the statement. DictOf says what the dict for the pairs is without the loop that makes it: the keys in the order in which they first occur, each with its last value; dict_unique shows that there is only one. phase1_wrong refutes seven other functions, among them one that stores nothing, one that stores in another order and one with a further read." },
  { id := "fc-reports", pyFile := "Lib/filecmp.py", pyFns := ["dircmp.report", "dircmp.report_partial_closure", "dircmp.report_full_closure", "demo"]
    statement := "report prints 'diff', left and right, and then, for each of left_only, right_only, same_files, diff_files, funny_files, common_dirs and common_funny that is not empty, sorts it and prints its text and the list; for the first two the directory and ':' stand between them. report_partial_closure calls report, and then, for each value of subdirs, prints an empty line and calls its report; report_full_closure does the same with report_full_closure of the values. demo gives sys.argv[1:] to getopt with the option r, raises GetoptError 'need exactly two args' if there are not two arguments, and calls report_full_closure of dircmp of the two if ('-r', '') is among the options, else report."
    source := "Lib/filecmp.py:213-248, 307-317", status := .proven
    prop := ``Fc.Reports, thm := some ``Fc.reports_proven
    notes := fcScope ++ "What print writes is the step's; the difftest compares its arguments." },
  { id := "fc-cmpfiles", pyFile := "Lib/filecmp.py", pyFns := ["cmpfiles", "_cmp", "_filter"]
    statement := "cmpfiles joins each name of common to both directories, calls _cmp of the two paths and shallow, and puts the name into the first, second or third list for 0, 1 or 2 (-3, -2 and -1 count from the end; another number is IndexError 'tuple index out of range'); it gives the tuple of the three lists. _cmp gives not abs(cmp(a, b, sh)), and 2 if cmp, abs or the truth of its outcome raises OSError or ValueError; another exception goes out. _filter gives the list of the items of flist that are not in skip, in their order."
    source := "Lib/filecmp.py:265-302", status := .proven
    prop := ``Fc.Compares, thm := some ``Fc.compares_proven
    notes := fcScope ++ "_cmp gives a bool or 2; in cmpfiles it is a number. An object that is no number is outside. _filter asks skip.__contains__, which it looks up once, before flist is iterated; here each question is the step x in skip, so that lookup, and a skip without __contains__, are not in the statement." }
]
end PyLean.TextLibs
