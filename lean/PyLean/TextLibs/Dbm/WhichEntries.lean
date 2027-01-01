import PyLean.TextLibs.Dbm.LiteEntries
import PyLean.TextLibs.Dbm.WrongLite1
import PyLean.TextLibs.Dbm.WrongLite2
import PyLean.TextLibs.Dbm.WrongLite3
import PyLean.TextLibs.Dbm.WrongLite4

/-! Lib/dbm/__init__.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def DmwHere : Prop := Law DmwOpen dmwOpen ∧ Law DmwWhich dmwWhich
theorem dmwHere : DmwHere := ⟨law dmwOpen_iff, law dmwWhich_iff⟩

def dbmWhichFrame : String := " Limits that all entries of this file share: a file, a module of a database and a flag are objects or values of the outside, which may give or raise anything, each time that they are asked. The functions os.fsencode, os.stat, io.open and __import__ are calls of the outside with their arguments; the globals _defaultmod, _modules and ndbm of the module stand in the state, and change. An exception is known by its class names and its text; error[0] is a class of this module under Exception, and not under OSError. The __context__ of an exception is not modelled. A call that is made in an except clause has the exception that is handled in the log (sys.exception()). An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. A with statement calls __exit__() of its file on each way out, and that of a file gives nothing true. "
def dbmWhichTried : String := " Difftest: difftest/textlibs_dbm.py: the real function runs with files and modules that write down each call and give or raise something made at random; no file is opened and no module imported. The model gets the same answers and must make the same calls, give the same outcome and leave the same globals."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def dbmWhichEntries : List Entry := [
  { id := "dbm-open", pyFile := "Lib/dbm/__init__.py", pyFns := ["open", "whichdb"]
    statement := "open(file, flag='r', mode=0o666). When the global _defaultmod is None, M = __import__(N, fromlist=['open']) for each N of 'dbm.sqlite3', 'dbm.gnu', 'dbm.ndbm', 'dbm.dumb', in this order, with a new list each time: an ImportError passes over that one; else _defaultmod = M when it is not true yet, and _modules[N] = M. When _defaultmod is still not true, an ImportError \"no dbm clone found; tried ['dbm.sqlite3', 'dbm.gnu', 'dbm.ndbm', 'dbm.dumb']\". Once _defaultmod is set, the next open() does not look for them again; after this ImportError it does. Then, when 'n' in flag, or whichdb(file) gives None: the module is _defaultmod when 'c' in flag or 'n' in flag, and else an error \"db file doesn't exist; use 'c' or 'n' flag to create a new db\". When whichdb(file) == '', an error 'db type could not be determined'. When it gives an N that is not in _modules, an error 'db type is N, but the module is not available'. Else the module is _modules[N]. The answer is that of the module's open(file, flag, mode). `in` is asked of flag each time: for a str it is that of texts, so 'rn' counts as one with 'n', and for a flag like 5 it is a TypeError. whichdb(filename), with B = os.fsencode(filename). (1) open(B + b'.pag', 'rb') is closed again, open(B + b'.dir', 'rb') too, and the answer is 'dbm.ndbm'. An OSError of this leads to: open(B + b'.db', 'rb') is closed again, and, when the global ndbm is not None, ndbm.open(B) is closed again, and the answer is 'dbm.ndbm'; when it is None, or after an OSError of this, the search goes on. (2) os.stat(B + b'.dat'), and Z = os.stat(B + b'.dir').st_size: when Z == 0, 'dbm.dumb'; else open(B + b'.dir', 'rb'), and 'dbm.dumb' when its read(1) is b\"'\" or b'\"'; the file is closed on each way, also after an exception of read(). When it is another byte, or after an OSError of this, the search goes on. (3) open(B, 'rb'), where an OSError gives None; S = f.read(16), and the file is closed; an OSError of read() goes on. '' when S has fewer than 4 bytes; 'dbm.sqlite3' when S is b'SQLite format 3\\x00'; 'dbm.gnu' when the first four bytes of S, as an int with the low byte first, are 0x13579ace, 0x13579acd or 0x13579acf; else ''. Other exceptions than these OSErrors go on."
    source := "Lib/dbm/__init__.py:41-95, 98-189", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.DmwHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.dmwHere
    notes := "Dbm/Which.lean. The order of the four bytes is that of a machine with the low byte first, as those of x86-64 and ARM are; the 'magic' of the last four bytes of S changes no answer. Not covered (NOT THE SHAPE): a read(16) whose answer is no bytes object (an empty file gives b'', which is covered: whichdb() gives ''), and an os.fsencode() that gives neither bytes nor an object. Wrong functions refuted (Dbm/WrongLite3.lean, Dbm/WrongLite4.lean): dmwOpen_wrong1 to 11, dmwWhich_wrong1 to 10." ++ utFrame ++ whFrame ++ dbmWhichFrame ++ dbmWhichTried }
]
end PyLean.TextLibs
