import PyLean.CoreLibs.NetMod.CjEntries
import PyLean.CoreLibs.NetMod.ErEntries
import PyLean.CoreLibs.NetMod.RsEntries
import PyLean.CoreLibs.NetMod.RpEntries
import PyLean.CoreLibs.NetMod.RqEntries
import PyLean.CoreLibs.NetMod.LawEntries

/-! Lib/http/cookiejar.py and Lib/urllib/{error,request,response,robotparser}.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.NetMod

open PyLean.Registry

def entries : List Entry := cjEntries ++ erEntries ++ rsEntries ++ rpEntries ++ rqEntries ++ lawEntries
end PyLean.CoreLibs.NetMod
