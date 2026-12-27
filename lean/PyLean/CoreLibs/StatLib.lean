import PyLean.Registry
import PyLean.CoreLibs.StatLib.Law

/-! Registry for Lib/stat.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.StatLib

open PyLean.Registry

private def limits : String :=
  "Where the C module _stat is built, `from _stat import *` replaces these functions: stat-twins says how the two differ. Scope limits: MemoryError; the module's constants are not replaced. Difftest: difftest/corelibs_stat_diff.py, which loads Lib/stat.py without _stat."

def entries : List Entry := [
  { id := "stat-imode", pyFile := "Lib/stat.py"
    pyFns := ["S_IMODE"]
    statement := "For any object: exactly `mode & 0o7777`, its result object or its exception. Three wrong functions are refuted (0o777, the mode itself, the type bits). stat-int-law gives the number."
    source := "Lib/stat.py:21-25", status := .proven
    prop := ``ImodeRow, thm := some ``imodeRow_proven, notes := limits },
  { id := "stat-ifmt", pyFile := "Lib/stat.py"
    pyFns := ["S_IFMT"]
    statement := "For any object: exactly `mode & 0o170000`, its result object or its exception. Three wrong functions are refuted (0o70000, the mode itself, the permission bits). stat-int-law gives the number."
    source := "Lib/stat.py:27-31", status := .proven
    prop := ``IfmtRow, thm := some ``ifmtRow_proven, notes := limits },
  { id := "stat-tests", pyFile := "Lib/stat.py"
    pyFns := ["S_ISDIR", "S_ISCHR", "S_ISBLK", "S_ISREG", "S_ISFIFO", "S_ISLNK", "S_ISSOCK"]
    statement := "Each of the seven, for any object: `mode & 0o170000`, then `==` of the result with the code of the type (0o040000, 0o020000, 0o060000, 0o100000, 0o010000, 0o120000, 0o140000 in the order of the functions); the object that `==` gives is returned as it is, and the first exception passes on. Exact for each; four wrong functions are refuted for each (`mode & code == code`, `mode == code`, another code, the masked mode)."
    source := "Lib/stat.py:36-42,50-76", status := .proven
    prop := ``TestRows, thm := some ``testRows_proven, notes := limits },
  { id := "stat-filemode", pyFile := "Lib/stat.py"
    pyFns := ["filemode"]
    statement := "For any object: the text of ten characters. The first is that of the first type in the order l s - b d c p for which the truth of `(mode & 0o170000) == code` holds, both operations being done anew for each type, and '?' if there is none. Each of the nine others is that of the first of its alternatives (r; w; both x and the special bit, the special bit, x) for which the truth of `(mode & bit) == bit` holds, or '-'. The first exception ends the call. Exact; four wrong functions are refuted."
    source := "Lib/stat.py:134-183", status := .proven
    prop := ``FilemodeRow, thm := some ``filemodeRow_proven
    notes := "The text is modelled as the list of its characters. " ++ limits },
  { id := "stat-int-law", pyFile := "Lib/stat.py"
    pyFns := ["S_IMODE", "S_IFMT", "S_ISDIR", "S_ISCHR", "S_ISBLK", "S_ISREG", "S_ISFIFO", "S_ISLNK", "S_ISSOCK", "filemode"]
    statement := "For every int n, negative and huge ones too: S_IMODE(n) is n % 4096 and S_IFMT(n) is n % 65536 - n % 4096; each type test is a bool, True just if n // 4096 % 16 is its number, so at most one is. filemode(n) against them: its first letter is d, c, b, -, p, l or s just if the test of that name is True, and ? just if none is; its nine other letters, read as r = 4, w = 2, x = 1 in each three, with s and t for x and the special bit and S and T for that bit alone, give S_IMODE(n) back."
    source := "Lib/stat.py:21-76,134-183; docs: stat.filemode", status := .proven
    prop := ``IntLaw, thm := some ``intLaw_proven, notes := limits },
  { id := "stat-twins", pyFile := "Lib/stat.py"
    pyFns := ["S_IMODE", "S_IFMT", "S_ISDIR", "S_ISCHR", "S_ISBLK", "S_ISREG", "S_ISFIFO", "S_ISLNK", "S_ISSOCK", "filemode"]
    statement := "Against Modules/_stat.c with a mode_t of w bits, 16 to 64: for 0 <= n < 2**w each of the ten C functions gives what the Python one gives, though filetype and fileperm are written in another way; for every other int each C function is OverflowError, where Python's filemode gives a text."
    source := "Lib/stat.py:21-76,134-183; Modules/_stat.c:292-465", status := .proven
    prop := ``Twins, thm := some ``twins_proven
    notes := "On a platform without doors, event ports and whiteouts, as Linux; macOS defines S_IFWHT, so there C's filemode(0o160000) begins with 'w' and Python's with '?'. unsigned long is 64 bits wide. " ++ limits }
]

end PyLean.CoreLibs.StatLib
