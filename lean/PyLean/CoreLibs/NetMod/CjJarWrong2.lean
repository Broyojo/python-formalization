import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjJarSpec
import PyLean.CoreLibs.NetMod.CjJarWrongDefs

/-! Lib/http/cookiejar.py, CPython 3.15.2: none of the wrong functions fulfils the statement of the function that it is named after. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

theorem jarIter_wrong2 : Refuted (jarIter_only nW) (jarIter_w2 nW) :=
  bad (jarIter_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem jarIter_wrong3 : Refuted (jarIter_only nW) (jarIter_w3 nW) :=
  bad (jarIter_only nW), (.int 1), { tape := [ok (tx ""), ok (tx "a")] }

theorem jarLen_wrong1 : Refuted (jarLen_only nW 60) (jarLen_w1 nW 60) :=
  bad (jarLen_only nW 60), (.int 1), { tape := [ok (.int 1), item (ob 5), ok (.at 0 []), no] }

theorem jarLen_wrong2 : Refuted (jarLen_only nW 60) (jarLen_w2 nW 60) :=
  bad (jarLen_only nW 60), (.int 1), { tape := [ok (tx ""), no] }

theorem jarLen_wrong3 : Refuted (jarLen_only nW 60) (jarLen_w3 nW 60) :=
  bad (jarLen_only nW 60), (.int 1), { tape := [ok (tx ""), no] }

theorem jarRepr_wrong1 : Refuted (jarRepr_only nW 60) (jarRepr_w1 nW 60) :=
  bad (jarRepr_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), item (.int 0), ok (ob 4), err "ValueError" 0] }

theorem jarRepr_wrong2 : Refuted (jarRepr_only nW 60) (jarRepr_w2 nW 60) :=
  bad (jarRepr_only nW 60), (ob 3), { tape := [ok (ob 0), ok (ob 5), no, ok (tx "a"), ok (ob 2), err "OSError" 0] }

theorem jarRepr_wrong3 : Refuted (jarRepr_only nW 60) (jarRepr_w3 nW 60) :=
  bad (jarRepr_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), item (.int 0), ok (ob 4), err "ValueError" 0] }

theorem jarStr_wrong1 : Refuted (jarStr_only nW 60) (jarStr_w1 nW 60) :=
  bad (jarStr_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), item (.int 0), ok (ob 4), err "ValueError" 0] }

theorem jarStr_wrong2 : Refuted (jarStr_only nW 60) (jarStr_w2 nW 60) :=
  bad (jarStr_only nW 60), (ob 3), { tape := [ok (ob 0), ok (ob 5), no, ok (tx "a"), ok (ob 2), err "OSError" 0] }

theorem jarStr_wrong3 : Refuted (jarStr_only nW 60) (jarStr_w3 nW 60) :=
  bad (jarStr_only nW 60), (ob 2), { tape := [ok (ob 4), ok (tx ""), item (.int 0), ok (ob 4), err "ValueError" 0] }
end PyLean.CoreLibs.NetMod
