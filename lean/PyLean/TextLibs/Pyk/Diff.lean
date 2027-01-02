import PyLean.TextLibs.Pyk.Model
import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_pyreplsmall.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The small files of Lib/_pyrepl; `x i` is the i-th argument that may be left out. -/
def kopPyk (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let kw := fun k => ((pairsIn k).bind clzKw).getD []
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "PK." then throw s else
  match (s.drop 3).toString, args with
  | "keys", [v] => go (pkKeys v)
  | "single", [.str k, .int i] => go (pkOne k i)
  | "push0", [o, e] => go (pkAbsPush o e)
  | "get0", [o] => go (pkAbsGet o)
  | "empty0", [o] => go (pkAbsEmpty o)
  | "init", [o, m] => go (pkInit o ⟨m, x 0, x 1, x 2⟩)
  | "push", [o, e] => go (pkPush o e)
  | "get", [o] => go (pkGet o)
  | "empty", [o] => go (pkEmpty o)
  | "trace", [f, l, a, k] => go (pkTrace ⟨f, l, a.members.getD [], kw k⟩)
  | "short", [t] => go (pkShort t (x 0))
  | "theme", [k] => go (pkTheme (kw k))
  | "fromre", [c, m, g] => go (pkFromRe c m g)
  | "fromtoken", [c, t, l] => match (lstIn l).bind (List.mapM numOf) with | some l => go (pkFromToken c t l) | none => throw s
  | "control", [c] => go (pkControl c)
  | "width", [.cons c (.cons k .nil)] => go (pkWidth (if k = .none then none else some k) c)
  | "len", [.str t] => go (pkLen t)
  | "unbracket", [.str t] => go (pkUnbracket t (x 0))
  | "fromtag", [c, t] => go (pkFromTag c t (x 0))
  | "fromsgr", [c, g] => go (pkFromSgr c g)
  | "isplain", [o] => go (pkIsPlain o)
  | "c.online", [o] => go (pkOnLine o)
  | "c.prompt", [.str t] => go (pkPrompt t)
  | "c.body", [b, c, i] => go (pkFragments (b, c, i))
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
