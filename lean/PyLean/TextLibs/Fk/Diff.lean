import PyLean.TextLibs.Fk.Main
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpforkserver.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- The pairs of a dict -/
def pairsOf (v : V) : Option (List (V × V)) := match v with | .dict (.dict l) | .dict l => (l.members.getD []).mapM (fun p => match p.members with | some [a, b] => some (a, b) | _ => none) | _ => none
/-- Lib/multiprocessing/forkserver.py; `x i` is the i-th argument that may be left out. -/
def kopFk (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "fsInit", [a] => go (serverStart a)
  | "fsStop", [a] => go (serverStop a)
  | "fsStopUnlocked", [a] => go (stopUnlocked a)
  | "fsPreload", [a, l] => go (setPreload (a, l, x 0))
  | "fsInherited", [a] => go (inheritedFds a)
  | "fsConnect", [a, l] => go (connectNew (a, l))
  | "fsEnsure", [a] => go (ensureRunning a)
  | "fsImportError", [p, i, n, .str c, .str t, h] =>
    let e : X := builtinX (String.ofList (c.map Char.ofNat)) (if c = cs "ModuleNotFoundError" then ["ImportError"] else []) t
    go (importErr p i n e (if h = .bool true then some e else none))
  | "fsHandlePreload", [p] => go (preloadAll ⟨p, x 0, x 1, x 2, x 3⟩)
  | "fsMain", [l, a, p] => go (serverMain ⟨l, a, p, x 0, x 1, x 2, x 3, x 4⟩)
  | "fsServeOne", [r, l, u, h] => match itemsU l, itemsU u, pairsOf h with | some l, some u, some h => go (serveOne r l u h) | _, _, _ => throw "lists"
  | "fsRead", [f] => go (readSigned f)
  | "fsWrite", [f, n] => go (do writeSigned f n; return .none)
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk
