import PyLean.CoreLibs.EmailMod.PolicyEntries
import PyLean.CoreLibs.EmailMod.MsgEntries
import PyLean.CoreLibs.EmailMod.FeedEntries

/-! Registry of the core of Lib/email -/

namespace PyLean.CoreLibs.EmailMod
def entries : List PyLean.Registry.Entry := policyEntries ++ msgEntries ++ feedEntries
end PyLean.CoreLibs.EmailMod
