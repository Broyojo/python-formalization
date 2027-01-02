import PyLean.TextLibs.Hma.Model
import PyLean.TextLibs.Zco.Diff

/-! Handler for the cases of difftest/textlibs_hmac.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/hmac.py; `x i` is the i-th argument that may be left out. -/
def kopHma (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let has : HmaHas := ⟨(s.drop (s.length - 2)).toString.startsWith "1", s.endsWith "1"⟩
  let kind : V → T := fun v => if isObj v then cs "AnObject" else if s.endsWith "Text" then cs "Text" else kindName v
  if !s.startsWith "H." then throw s else
  match (s.drop 2).toString, args with
  | "shake", [v] => go (do return .bool (← hmaShakeV v))
  | "shakeOf", [v] => go (do return .bool (← hmaShake (← hmaCons v)))
  | "same", [v] => go (do match ← hmaCons v with | .given u => return .bool (u = v) | _ => return .bool false)
  | "make", [v] => go (do hmaMake (← hmaCons v) (x 0))
  | "size", [v, d] => go (hmaSize ⟨v, d, x 0⟩)
  | "init", [o, k] | "initText", [o, k] => go (hmaInit kind ⟨o, k, x 0, x 1⟩)
  | "ossl", [o, k, m, d] => go (hmaInner "_hashopenssl.hmac_new" ⟨o, k, m, d⟩)
  | "hacl", [o, k, m, d] => go (hmaInner "_hmac.new" ⟨o, k, m, d⟩)
  | "old", [o, k, m, d] => go (hmaOld ⟨o, k, m, d⟩)
  | "name", [o] => go (hmaTitle o)
  | "update", [o, m] => go (hmaUpdate (o, m))
  | "copy", [o] => go (hmaCopy o)
  | "current", [o] => go (hmaCurrent o)
  | "digest", [o] => go (hmaDigest "digest" o)
  | "hexdigest", [o] => go (hmaDigest "hexdigest" o)
  | "new", [k] => go (hmaNew ⟨k, x 0, x 1⟩)
  | "whole", [k, m, d] | "wholeText", [k, m, d] => go (hmaWhole kind (k, m, d))
  | t, [o, k, m, d] => if t.startsWith "priv" then go (hmaPriv has ⟨o, k, m, d⟩) else throw s
  | t, [k, m, d] => if t.startsWith "one" then go (hmaOne has (k, m, d)) else throw s
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
