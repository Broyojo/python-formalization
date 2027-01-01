import PyLean.TextLibs.Ctu.Util
import PyLean.TextLibs.Dbm.WrongDumb

/-! Lib/ctypes/util.py: wrong functions that the laws of Ctu/Util.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- KeyboardInterrupt, which is no Exception -/
def cuKbd : A := .error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
def elf : A := .ok (bytesV [127, 69, 76, 70])
def cuW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("name", .ok (st "/t/x")), ("stdout", o 30), ("machine", .ok (st "x86_64")), ("platform", .ok (st "linux"))])
  (r ++ [("io.open", [o 20]), ("with", [o 21]), ("read", [elf]), ("re.escape", [.ok (st "m")]), ("os.fsencode", [.ok (bz "x")]), ("shutil.which", [.ok (st "/bin/gcc")]), ("tempfile.NamedTemporaryFile", [o 22]), ("dict", [o 23]), ("subprocess.Popen", [o 24]), ("re.findall", [.ok (V.list [bz "libm.so", bz "libm.a"])]), ("_is_elf", [no, yes]), ("os.fsdecode", [.ok (st "libm.so.6")]),
  ("re.search", [o 25]), ("group", [.ok (bz "libm.so.6")]), ("struct.calcsize", [.ok (.int 8)]), ("os.uname", [o 26]), ("os.environ.get", [.ok (st "/a:/b")]), ("communicate", [.ok (V.list [bz "out", bz ""])]), ("_findSoname_ldconfig", [nn]), ("_findLib_gcc", [o 27]), ("_get_soname", [nn, .ok (st "libm.so.6")]), ("_findLib_ld", [o 28]), ("find_library", [o 29]), ("import", [o 31]), ("LoadLibrary", [o 32]), ("dllist", [o 33])])
/-- The program can not be started. -/
def cuN : World := cuW [("subprocess.Popen", [oops "FileNotFoundError" ["OSError"]])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
