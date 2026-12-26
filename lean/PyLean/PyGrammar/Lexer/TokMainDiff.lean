import PyLean.CoreLibs.Cli.Replay
import PyLean.PyGrammar.Lexer.TokMain
import PyLean.PyGrammar.Lexer.TokCompile

/-! Difftest of `_main` of Lib/tokenize.py: a recorded run is replayed (CoreLibs/Cli/Replay.lean). -/

namespace PyLean.PyGrammar.TokMain

open Lean PyLean PyLean.CoreLibs.Cli.Replay

def tokR (j : Json) : TSys PyExc S TextLibs.Base64.Val Nat where
  toCliSys := cliR j
  tokenize r := askV "tokenize" [valJ r]
  cTokens r := askV "ctokens" [valJ r]
  lines t x := askV "lines" [valJ t, toJson x]
  next it := do
    let j ← ask "next" [valJ it]
    return match j.getObjVal? "end" with
      | .ok _ => none
      | .error _ => some (jVal j)
  slice13 o := askV "slice13" [valJ o]
  pair o := do
    match ← ask "pair" [valJ o] with
    | .arr #[a, b] => return (jVal a, jVal b)
    | _ => stop "no pair"
  fuel := 200

/-- `tokmain.compile`: calls of `_compile` on a new cache. An argument is a number; `fast`, `hashes` and `errs` say whether it is an
`int` or a `str`, why it is not hashable, and what `re.compile` raises for it. A compiled pattern is the number of its call, so the
cached function is run with the count of the calls so far. The answer is each result with `cache_info()`, and the calls of
`re.compile` with their flags. -/
def runCompile (j : Json) : Except String Json := do
  let arr (k : String) : Array Json := ((j.getObjVal? k).toOption.bind fun a => a.getArr?.toOption).getD #[]
  let fast := arr "fast"
  let hashes := arr "hashes"
  let errs := arr "errs"
  let KO : CoreLibs.Functools.MkKeyOps Nat := ⟨fun a => fast.getD a .null == .bool true, fun _ => 0⟩
  let H (a : Nat) : Option PyExc := (hashes.getD a .null).getStr?.toOption.map .typeError
  let mut s : CoreLibs.Functools.CLru (CoreLibs.Functools.CacheKey Nat) Int := CoreLibs.Functools.emptyC
  let mut outs : Array Json := #[]
  let mut log : Array Json := #[]
  for c in arr "calls" do
    let c ← c.getArr?
    let args ← (← (c.getD 0 .null).getArr?).toList.mapM (·.getNat?)
    let kwds ← (← (c.getD 1 .null).getArr?).toList.mapM fun p => do
      let p ← p.getArr?
      return ((← (p.getD 0 .null).getStr?), (← (p.getD 1 .null).getNat?))
    -- a probe says whether, and how, this call reaches `re.compile`
    let probe : Nat → Int → Py Int := fun a f => .error (.named "probe" s!"[{a},{f}]")
    match (TokCompile.compile KO probe H 0 0 args kwds s).1 with
    | .error (.named "probe" m) => log := log.push (← Json.parse m)
    | _ => pure ()
    let n := log.size
    let rc : Nat → Int → Py Int := fun a _ => match (errs.getD a .null).getStr? with
      | .ok e => .error (.named e "")
      | .error _ => .ok (n : Nat)
    let r := TokCompile.compile KO rc H 0 0 args kwds s
    s := r.2
    outs := outs.push (Json.arr #[match r.1 with | .ok v => toJson v | .error e => toJson e.className, toJson s.hits, toJson s.misses,
      toJson s.links.length])
  return Json.mkObj [("ok", Json.arr #[Json.arr outs, Json.arr log])]

def runMain (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "tokmain.main" => some (result (fun _ => .null) j (main (tokR j) (argsOf j)))
  | "tokmain.compile" => some (runCompile j)
  | "tokmain.parser" => some (.ok (parserJ tokParser))
  | _ => none

end PyLean.PyGrammar.TokMain
