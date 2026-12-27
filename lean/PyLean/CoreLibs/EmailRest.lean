import PyLean.CoreLibs.EmailRest.StageEntries
import PyLean.CoreLibs.EmailRest.SmallEntries
import PyLean.CoreLibs.EmailRest.MimeEntries
import PyLean.CoreLibs.EmailRest.CharsetEntries
import PyLean.CoreLibs.EmailRest.HeaderEntries
import PyLean.CoreLibs.EmailRest.ContentEntries
import PyLean.CoreLibs.EmailRest.HeaderRegEntries
import PyLean.CoreLibs.EmailRest.LawEntries

/-! Registry of the rest of Lib/email -/

namespace PyLean.CoreLibs.EmailRest
def entries : List PyLean.Registry.Entry := restLaws ++ smallEntries ++ mimeEntries ++ charsetEntries ++ headerEntries ++ contentEntries ++ headerregEntries ++ lawEntries
end PyLean.CoreLibs.EmailRest
