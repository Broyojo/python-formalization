import PyLean.ImportSys.ResDiff
import PyLean.ImportSys.MetaBucket
import PyLean.ImportSys.MetaFast

/-!
Differential-testing handler for the `mds` cases of `difftest/importsys_meta.py`: `importlib.
metadata` bodies over the scripted objects of `importsys_res.py` (`ResDiff.lean`'s dispatcher:
every callback logged in order). The outcome is the log and one result per operation of the
case's sequence (a value, `end` for `StopIteration`, `!Cls:msg` for another exception).
-/

namespace PyLean.ImportSys.Meta

open Lean PyLean.ImportSys PyLean.ImportSys.Zip PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-- Dict key equality for the key values of the cases (`str`, `None`, `bool`): no user code. -/
def keyEq : V Nat → V Nat → Bool
  | .str a, .str b => a == b
  | .none, .none => true
  | .bool a, .bool b => a == b
  | _, _ => false

/-- The dispatcher of the cases: `==` of two `bool`s or `None`s, or of one of them and a `str`,
runs no user code (the shared dispatcher only compares `str`s), and calling the validator
function `VAL` (`.cls "VAL"`) is `v in ('a', True)`. -/
def mdsD (d : D RS Nat) : D RS Nat :=
  { d with
    eq := fun a b => match a, b with
      | .bool x, .bool y => pure (.bool (x == y))
      | .none, .none => pure (.bool true)
      | .bool _, .none | .none, .bool _ | .bool _, .str _ | .str _, .bool _
      | .none, .str _ | .str _, .none => pure (.bool false)
      | _, _ => d.eq a b
    call := fun f args kw => match f, args with
      | .cls "VAL", [x] => pure (.bool (match x with
          | .str s => s == u "a" | .bool true => true | _ => false))
      | _, _ => d.call f args kw }

def bkL : Lens RS (BCache Nat) := ⟨(·.bk), fun s c => { s with bk := c }⟩
def genL (i : Nat) : Lens RS GenSt :=
  ⟨fun s => s.gens.getD i .done, fun s g => { s with gens := s.gens.set i g }⟩
def bitL : Lens RS BIt :=
  ⟨fun s => { gen := s.bitGen, keys := s.bitKeys.map fun (a, b, c) => { used := a, pos := b, len := c } },
   fun s b => { s with bitGen := b.gen, bitKeys := b.keys.map fun k => (k.used, k.pos, k.len) }⟩
def pvcL : Lens RS PvChain := ⟨(·.pvc), fun s n => { s with pvc := n }⟩

def pyExcStr (e : PE Nat) : String :=
  let msg := match e.args with
    | [.str t] => toS t
    | [] => ""
    | _ => "?"
  s!"!{e.cls}:{msg}"

/-- One exception's outcome as the harness writes it. -/
def excRes (e : PE Nat) : String :=
  if e.isA "StopIteration" then "end" else pyExcStr e

def encNext : Option (V Nat) → String
  | some v => encV v
  | none => "end"

/-- The state of the operation loop: the interpreter state, the results, the values of the
`_get_values` generators made so far, and whether `iter(b)` was taken. -/
abbrev MdsAcc := RS × List String × List (V Nat) × Bool

def mdsStep (d : D RS Nat) (it : V Nat) (kf : V Nat → R RS Nat (V Nat)) (vf : Option (V Nat))
    (fuel : Nat) (acc : MdsAcc) (o : Json) : MdsAcc :=
  let (s, rs, vals, hasIt) := acc
  let a := (o.getArr?.toOption.getD #[])
  let k := ((a.getD 0 .null).getStr?.toOption.getD "")
  let arg := jVal (a.getD 1 .null)
  match k with
  | "get" =>
    let i := vals.length
    let s := { s with gens := s.gens ++ [.done] }
    match bkGetitem d (genL i) vf arg s with
    | (s1, .ok b) => (s1, rs ++ [if b then "gen" else "empty"], vals ++ [arg], hasIt)
    | (s1, .error e) => ({ s1 with gens := s1.gens.dropLast }, rs ++ [excRes e], vals, hasIt)
  | "next" =>
    let i := ((a.getD 1 .null).getNat?.toOption.getD 0)
    if vals.length ≤ i then (s, rs ++ ["!IndexError:list index out of range"], vals, hasIt) else
    match gvNext d keyEq bkL (genL i) it kf vf (vals.getD i .none) fuel s with
    | (s1, .ok r) => (s1, rs ++ [encNext r], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | "in" =>
    match bkContains d keyEq bkL it kf vf arg fuel s with
    | (s1, .ok b) => (s1, rs ++ [encV (.bool b)], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | "iter" => ({ s with bitGen := .ready, bitKeys := none }, rs ++ ["it"], vals, true)
  | "inext" =>
    if !hasIt then (s, rs ++ ["skip"], vals, hasIt) else
    match bkIterNext d keyEq bkL bitL it kf vf fuel s with
    | (s1, .ok r) => (s1, rs ++ [encNext r], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | _ => (s, rs ++ ["?"], vals, hasIt)

def pvStep (d : D RS Nat) (it : V Nat) (fuel : Nat) (acc : RS × List String) (_ : Json) :
    RS × List String :=
  match pvNext d keyEq bkL (genL 0) (genL 1) pvcL it fuel 4 acc.1 with
  | (s2, .ok r) => (s2, acc.2 ++ [encNext r])
  | (s2, .error e) => (s2, acc.2 ++ [excRes e])


/-! ### `fast`: `FastPath` over fake `os.listdir`/`os.stat`/`zipfile.Path`/`pathlib.Path` -/

/-- Key equality of the `lru_cache` keys of the cases (`(cls, root)`, `mtime`, `(None,)`). -/
partial def keyEqV : V Nat → V Nat → Bool
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .cls a, .cls b => a == b
  | .tup xs, .tup ys => xs.length == ys.length && (xs.zip ys).all (fun (x, y) => keyEqV x y)
  | _, _ => false

def tagIdx (pre : String) : V Nat → Option Nat
  | .cls n => if n.startsWith pre then (n.drop pre.length).toNat? else none
  | _ => none

def fpObjL (o : V Nat) : Lens RS (FPObj Nat) :=
  let i := (tagIdx "FP" o).getD 0
  ⟨fun s => match s.fps[i]? with
      | some (r, j, l) => { root := r, joinpath := j, lookup := l.map fun es => { ents := es } }
      | none => {},
   fun s st => { s with fps := s.fps.set i (st.root, st.joinpath, st.lookup.map (·.ents)) }⟩

def fpNL : Lens RS (Lru Nat) := ⟨fun s => { ents := s.fpN }, fun s c => { s with fpN := c.ents }⟩

def envRoot (env : Json) (root : V Nat) (k : String) : Option Json :=
  let r := match root with | .str t => toS t | _ => "?"
  ((env.getObjVal? r).toOption.bind fun e => (e.getObjVal? k).toOption)

def logStr : V Nat → String
  | .str t => toS t
  | v => encV v

def fastX (d : D RS Nat) (env : Json) : FX RS Nat where
  alloc := fun s => ({ s with fps := s.fps ++ [(.none, none, none)] }, .ok (.cls s!"FP{s.fps.length}"))
  listdir p := do
    logR s!"listdir:{logStr p}"
    let key : V Nat := match p with | .str [46] => .str [] | v => v
    match envRoot env key "ls" with
    | some j => match j.getObjVal? "r" with
      | .ok a => RE.raise (jExcP a)
      | .error _ => pure ((((j.getObjVal? "v").toOption.bind (·.getArr?.toOption)).getD #[]).toList.map
          fun x => .str (u ((x.getStr?.toOption).getD "")))
    | none => pure []
  zipPath root := do
    logR s!"zip:{logStr root}"
    runOut (envRoot env root "zip") (pure .none)
  stMtime p := do
    logR s!"stat:{logStr p}"
    runOut (envRoot env p "st") (pure .none)
  path2 a b := do
    logR s!"path:{logStr a}:{logStr b}"
    match a, b with
    | .str x, .str y => pure (.str (x ++ [47] ++ y))
    | _, _ => RE.raise (mkE "TypeError" "~path")
  hasFork := true
  registerAtFork _ := pure ()
  mkLookup self cs := do
    let root := match (fpObjL self).get with
      | g => fun s => match (g s).root with | .str t => t | _ => []
    let r ← fun s => (s, .ok (root s))
    let (infos, eggs) ← lookupInit d self r (pure (cs.filterMap fun v => match v with | .str t => some t | _ => none))
    fun s => ({ s with lks := s.lks ++ [(infos, eggs)] }, .ok (.cls s!"LK{s.lks.length}"))

/-- The dispatcher of the `fast` cases: `fp.joinpath` of a `FastPath` value is `fpJoinpath`, and
`lk.search(p)` of a `Lookup` value is `Lookup.search` (`lookupSearch`; the case passes the name,
`None` or a `str`, for `Prepared(name)`). -/
def fastD (d : D RS Nat) (env : Json) : D RS Nat :=
  { d with
    getattr := fun v a => match tagIdx "FP" v, tagIdx "LK" v with
      | some i, _ => if a == "joinpath" then pure (.cls s!"FPJ{i}") else d.getattr v a
      | _, some k => if a == "search" then pure (.cls s!"LKS{k}") else d.getattr v a
      | _, _ => d.getattr v a
    call := fun f args kw => match tagIdx "FPJ" f, tagIdx "LKS" f, args with
      | some i, _, [c] => fpJoinpath d (fastX d env) fpObjL (.cls s!"FP{i}") c
      | _, some k, [p] => fun s => match s.lks[k]? with
        | some (infos, eggs) => (s, .ok (.tup (lookupSearch infos eggs (match p with | .str t => some t | _ => none))))
        | none => (s, .error (mkE "RuntimeError" "~lk"))
      | _, _, _ => d.call f args kw }

/-- The harness's encoding: `FastPath`s and `Lookup`s numbered in order of first appearance
(one counter), lists as `[..]`. -/
partial def fastEnc (seen : List String) : V Nat → List String × String
  | v@(.cls n) =>
    if n.startsWith "FP" || n.startsWith "LK" then
      match seen.idxOf? n with
      | some k => (seen, (if n.startsWith "FP" then "fp" else "lk") ++ toString k)
      | none => (seen ++ [n], (if n.startsWith "FP" then "fp" else "lk") ++ toString seen.length)
    else (seen, encV v)
  | .tup xs =>
    let (sn, parts) := xs.foldl (fun (acc : List String × List String) x =>
      let (s1, e) := fastEnc acc.1 x
      (s1, acc.2 ++ [e])) (seen, [])
    (sn, "[" ++ ",".intercalate parts ++ "]")
  | v => (seen, encV v)

def runFast (j : Json) (seq : List Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let env := (j.getObjVal? "env").toOption.getD (Json.mkObj [])
  let X := scriptX objs
  let T := scriptT objs (Json.mkObj []) 0
  let d0 := knot X T 40
  let d := fastD d0 env
  let FXi := fastX d env
  let fuel := 20
  let step (acc : RS × List String × List String × List (V Nat)) (o : Json) :
      RS × List String × List String × List (V Nat) :=
    let (s, rs, seen, fps) := acc
    let a := (o.getArr?.toOption.getD #[])
    let k := ((a.getD 0 .null).getStr?.toOption.getD "")
    let a1 := a.getD 1 .null
    let fp := fps.getD ((a1.getNat?.toOption).getD 0) .none
    let arg2 := jVal (a.getD 2 .null)
    let arg2 := match a.getD 2 .null with | .num n => .int n.mantissa | _ => arg2
    let fin (r : RS × Except (PE Nat) (V Nat)) (fps' : List (V Nat)) :=
      match r with
      | (s1, .ok v) => let (sn, e) := fastEnc seen v; (s1, rs ++ [e], sn, fps')
      | (s1, .error e) => (s1, rs ++ [excRes e], seen, fps)
    match k with
    | "new" =>
      let root := jVal (match a1 with | .str t => Json.mkObj [("s", t)] | x => x)
      match fpCall keyEqV FXi fpNL fpObjL (.cls "FastPath") root s with
      | (s1, .ok v) => fin (s1, .ok v) (fps ++ [v])
      | r => fin r fps
    | "children" => fin ((do let cs ← fpChildren d T keyEqV FXi fpObjL fp fuel; pure (V.tup cs) : R RS Nat (V Nat)) s) fps
    | "mtime" => fin (fpMtime d FXi fpObjL fp s) fps
    | "lookup" => fin (fpLookup d T keyEqV FXi fpObjL fp arg2 fuel s) fps
    | "search" =>
      let nm : V Nat := match a.getD 2 .null with | .str t => .str (u t) | _ => .none
      fin (fpSearch d T keyEqV FXi fpObjL fp nm fuel s) fps
    | "join" => fin (fpJoinpath d FXi fpObjL fp (.str (u "c")) s) fps
    | "inval" => fin (mpfInvalidate fpNL s) fps
    | "sp" =>
      let roots : List (V Nat) := ((a1.getArr?.toOption.getD #[]).toList.map fun x => .str (u ((x.getStr?.toOption).getD "")))
      let nm : V Nat := match a.getD 2 .null with | .str t => .str (u t) | _ => .none
      let T' : Ext RS Nat := { T with }
      let d' : D RS Nat := { d with
        iter := fun v => match v with
          | .cls "SPSRC" => pure v
          | .tup xs => fun s => ({ s with spa := xs }, .ok (.cls "SPACT"))
          | _ => d.iter v
        next := fun it => match it with
          | .cls "SPSRC" => fun s => match s.spl with
            | x :: rest => ({ s with spl := rest }, .ok (some x))
            | [] => (s, .ok none)
          | .cls "SPACT" => fun s => match s.spa with
            | x :: rest => ({ s with spa := rest }, .ok (some x))
            | [] => (s, .ok none)
          | _ => d.next it }
      let s0 := { s with spl := roots }
      match searchPaths d' (.cls "SPSRC") s0 with
      | (s1, .error e) => (s1, rs ++ [excRes e], seen, fps)
      | (s1, .ok ch) =>
        let rec go : Nat → RS → SpChain Nat → List String → List String → RS × List String × List String
          | 0, s, _, sn, out => (s, sn, out ++ ["fuel"])
          | n + 1, s, c, sn, out =>
            match spNext d' T' keyEqV FXi fpNL fpObjL (.cls "FastPath") nm fuel 40 c s with
            | (s2, .ok (.ok (some v), c2)) => let (sn2, e) := fastEnc sn v; go n s2 c2 sn2 (out ++ [e])
            | (s2, .ok (.ok none, _)) => (s2, sn, out ++ ["end"])
            | (s2, .ok (.error e, c2)) => go n s2 c2 sn (out ++ [excRes e])
            | (s2, .error e) => (s2, sn, out ++ [excRes e])
        let (s2, sn, out) := go 30 s1 ch seen []
        (s2, rs ++ ["<" ++ ",".intercalate out ++ ">"], sn, fps)
    | _ => (s, rs ++ ["?"], seen, fps)
  let (s, rs, _, _) := seq.foldl step ({} , [], [], [])
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson s.log), ("res", toJson rs)])])

def runMds (j : Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let X := scriptX objs
  let T := scriptT objs (Json.mkObj []) 0
  let d := mdsD (knot X T 40)
  let op ← (← j.getObjVal? "op").getStr?
  if op == "fast" then return ← runFast j (← (← j.getObjVal? "seq").getArr?).toList
  let vj := (j.getObjVal? "valid").toOption.getD .null
  let validator : V Nat := match vj with
    | .str "VAL" => .cls "VAL"
    | .null => .none
    | o => jVal o
  let seq := (← (← j.getObjVal? "seq").getArr?).toList
  let kf : V Nat → R RS Nat (V Nat) := fun x => d.getattr x "name"
  let fuel := 40
  let (s, rs) : RS × List String :=
    if op == "prefer" then
      match preferValid bkL (genL 0) (genL 1) pvcL d (.obj 0) ({ gens := [.done, .done] } : RS) with
      | (s1, .error e) => (s1, [pyExcStr e])
      | (s1, .ok it) => seq.foldl (pvStep d it fuel) (s1, [])
    else
      match bkInit d bkL (.obj 0) validator ({} : RS) with
      | (s1, .error e) => (s1, [pyExcStr e])
      | (s1, .ok (it, vf)) =>
        let (s2, rs, _, _) := seq.foldl (mdsStep d it kf vf fuel) (s1, [], [], false)
        (s2, rs)
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson s.log), ("res", toJson rs)])])

def mdsFns : List String := ["mds"]

end PyLean.ImportSys.Meta
