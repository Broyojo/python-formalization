import PyLean.CoreLibs.Warn.DiffWe
import PyLean.CoreLibs.Warn.DiffOps
import PyLean.CoreLibs.Warn.DiffCall
import PyLean.CoreLibs.Warn.DiffCtx
import PyLean.CoreLibs.Warn.DiffFmt

/-! The `warn` area's difftest handler: `warn_explicit` cases (`DiffWe`), filters-list and `-W`
cases (`DiffOps`), `warnings.warn` cases (`DiffCall`) `catch_warnings` cases (`DiffCtx`), and formatting, showing, `_match_filename` and `deprecated`
cases (`DiffFmt`). -/

namespace PyLean.CoreLibs.Warn

open PyLean.Diff

def handler : Handler := fun fn j =>
  (weHandler fn j).orElse fun _ => (opsHandler fn j).orElse fun _ =>
    (callHandler fn j).orElse fun _ => (ctxHandler fn j).orElse fun _ => fmtHandler fn j

end PyLean.CoreLibs.Warn
