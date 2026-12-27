import PyLean.CoreLibs.SockServMod.Entries
import PyLean.CoreLibs.SockServMod.LawEntries

/-! Lib/socketserver.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.SockServMod

open PyLean.Registry

def entries : List Entry := stepEntries ++ lawEntries
end PyLean.CoreLibs.SockServMod
