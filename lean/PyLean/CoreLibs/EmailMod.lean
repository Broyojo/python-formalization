import PyLean.CoreLibs.EmailMod.PolicyEntries
import PyLean.CoreLibs.EmailMod.MsgEntries

/-! Registry of the core of Lib/email -/

namespace PyLean.CoreLibs.EmailMod
def entries : List PyLean.Registry.Entry := policyEntries ++ msgEntries
end PyLean.CoreLibs.EmailMod
