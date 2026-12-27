import PyLean.CoreLibs.EmailMod.PolicyEntries
import PyLean.CoreLibs.EmailMod.MsgEntries
import PyLean.CoreLibs.EmailMod.FeedEntries
import PyLean.CoreLibs.EmailMod.GenEntries
import PyLean.CoreLibs.EmailMod.LawEntries

/-! Registry of the core of Lib/email -/

namespace PyLean.CoreLibs.EmailMod
def entries : List PyLean.Registry.Entry := policyEntries ++ msgEntries ++ feedEntries ++ genEntries ++ lawEntries
end PyLean.CoreLibs.EmailMod
