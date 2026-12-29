import PyLean.Registry
import PyLean.TextLibs.Os.DirsWrong

/-! Entries of Lib/os.py -/

namespace PyLean.TextLibs

open PyLean.Registry

def osEntries : List Entry := [
  { id := "os-makedirs", pyFile := "Lib/os.py", pyFns := ["makedirs", "removedirs", "renames"]
    statement := "makedirs, with mode, exist_ok and parent_mode given or left out (0o777, False and None then): the name is split, and the head again when there is no tail; with a head and a tail, and no such head, the head is made first by the same function and with the same exist_ok: with parent_mode as both of its modes, or with 0o777, and not with mode, when parent_mode is None; a FileExistsError of this counts for nothing, any other exception goes on. Then a tail equal to os.curdir, to its bytes when the tail is bytes, ends the call. In all other cases mkdir gets the name and mode; its OSError goes on unless exist_ok is true and the name is a directory, which is asked only then. removedirs: rmdir of the name, whose errors go on; then, after the same splitting, the head is removed and split as long as there are a head and a tail; an OSError of rmdir ends this and counts for nothing, other exceptions go on. renames: the head of the new name is made by makedirs with its defaults when there are a head and a tail and no such head; then rename gets both names; then the head of the old name is removed as by removedirs, and an OSError of it counts for nothing. The result is None each time."
    source := "Lib/os.py:222-307", status := .proven
    prop := ``Pdb.Out.Dt.Pd.Os.DirsHere, thm := some ``Pdb.Out.Dt.Pd.Os.dirsHere
    notes := "MakedirsLaw with MakedirsAt, MakedirsBody, SplitTwice, CdirAt and MakeAt, RemovedirsLaw with RemovedirsAt and PruneAt, RenamesLaw with RenamesAt and RenamesEnd, three conjuncts of DirsHere (Os/Dirs.lean, Os/DirsWrong.lean). An iff for each proves that the law leaves one result. The law is said for each number of nested calls or turns, and second that when a number is enough for a result, every larger one gives the same. Wrong functions refuted: seven, four and four (Os/DirsWrong.lean). Each call of the outside is in a log with its arguments, and may give or raise anything and change attributes; what it gives may depend on all calls before (Pdb/Out.lean). mkdir, rmdir, rename, path.split, path.exists and path.isdir are such calls, and so are the truth of an object, isinstance and == for an object, and bytes(os.curdir, 'ASCII'); an exception has the names of its class and bases and its text, so that a subclass is caught as in Python. Limits: os.path.split gives a pair; isinstance gives True or False; an __eq__ gives no NotImplemented; bytes, floats and other objects that are no None, bool, int, text, list, tuple or dict are objects, whose truth and equality are calls; makedirs and removedirs are not replaced in the module; nothing is said when the splitting has no end (a RecursionError or an endless loop)." }
]

end PyLean.TextLibs
