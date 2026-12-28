import PyLean.CoreLibs.SubprocMod.Entries
import PyLean.CoreLibs.SubprocMod.LawEntries
import PyLean.CoreLibs.SubprocMod.ExecEntries

/-! Lib/subprocess.py on POSIX, CPython 3.15.2 -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean.Registry

def entries : List Entry := stepEntries ++ lawEntries ++ execEntries
end PyLean.CoreLibs.SubprocMod
