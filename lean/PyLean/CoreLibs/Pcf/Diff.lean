import PyLean.DiffCore
import PyLean.CoreLibs.Pcf.Model

/-! The cases of difftest/corelibs_pcf.py: calls in a row on one `_Py_path_config`. -/

namespace PyLean.CoreLibs.Pcf.Diff
open Lean PyLean.Diff

structure R where
  log : List String
  tapes : List (String × List (Int × Option T))
  made : Nat
def str (t : T) : String := String.ofList (t.map Char.ofNat)
def show1 : Option T → String
  | none => "NULL"
  | some t => if t.length < 300 then s!"'{str t}'" else s!"'{str (t.take 5 ++ t.drop (t.length - 5))}...{t.length}'"
def pop (k : String) (dflt : Int × Option T) (r : R) : (Int × Option T) × R :=
  match r.tapes.lookup k with
  | some (a :: l) => (a, { r with tapes := r.tapes.map fun p => if p.1 = k then (k, l) else p })
  | _ => (dflt, r)
def note (t : String) (r : R) : R := { r with log := t :: r.log }
def ident : Option Nat → String | none => "NULL" | some n => s!"p{n}"
def memory (r : R) : Option Nat × R :=
  let ((n, _), r) := pop "memory" (1, none) r
  if n = 0 then (none, r) else (some r.made, { r with made := r.made + 1 })
def world : World Nat String T R where
  free p r := note s!"free {ident p}" r
  dup t r := memory (note s!"dup {show1 (some t)}" r)
  malloc n r := memory (note s!"malloc {n}" r)
  setString t r := let ((n, _), r) := pop "setstring" (1, none) (note s!"setstring {show1 (some t)}" r); (if n = 0 then some "told to fail" else none, r)
  getcwd n r := let ((k, t), r) := pop "getcwd" (1, some ("/cwd".toList.map Char.toNat)) (note s!"getcwd {n}" r); (if k = 0 then none else t, r)
  readlink p n r :=
    let ((k, t), r) := pop "readlink" (-1, none) (note s!"readlink {show1 (some p)} {n}" r)
    (if k > 0 ∧ p.length ≥ 4096 then (-1, []) else (k, t.getD []), r)
  realpath p n r := let ((_, t), r) := pop "realpath" (0, none) (note s!"realpath {show1 (some p)} {n}" r); (t, r)
  fromWide t r := let ((k, _), r) := pop "fromwide" (1, none) (note s!"fromwide {show1 (some t)}" r); (if k = 0 then none else some t, r)

def text (j : Json) : Except String (Option T) := match j with | .null => pure none | j => do pure (some ((← j.getStr?).toList.map Char.toNat))
def status : Status String → String | .ok => " ok" | .exc e => s!" {e}" | .noMemory f => s!"{f} memory allocation failed"
def fields (g : Paths Nat) : List String :=
  let one (x : Option (Nat × T)) : String := s!"{ident (ptr x)}={show1 (x.map (·.2))}"
  [" ".intercalate ([g.program_full_path, g.prefix_, g.exec_prefix, g.stdlib_dir, g.module_search_path, g.calculated_module_search_path, g.program_name, g.home].map one ++ [toString g.is_python_build]),
   " ".intercalate ([getSearchPath g, getPath g, getStdlibDir g, getPrefix g, getExecPrefix g, getProgramFullPath g, getPythonHome g, getProgramName g].map ident)]
def showConfig (c : Config) : String := " ".intercalate ([c.prefix_, c.exec_prefix, c.stdlib_dir, c.program_name, c.home, c.executable].map show1 ++ [toString c.is_python_build])

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let tapes ← (← (← j.getObjVal? "tapes").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let l ← (← p[1]!.getArr?).toList.mapM fun a => do let a ← a.getArr?; pure (← a[0]!.getInt?, ← text a[1]!)
    pure (← p[0]!.getStr?, l)
  let mut r : R := ⟨[], tapes, 0⟩
  let mut g : Paths Nat := ⟨none, none, none, none, none, none, none, none, 0⟩
  for c in (← (← j.getObjVal? "calls").getArr?).toList do
    let c ← c.getArr?
    let f ← c[0]!.getStr?
    let mut e : End := .returns
    if f = "read" ∨ f = "update" then
      let a ← c[1]!.getArr?
      let paths ← (← a[7]!.getArr?).toList.mapM fun x => do pure ((← text x).getD [])
      let cfg : Config := ⟨← text a[0]!, ← text a[1]!, ← text a[2]!, ← text a[3]!, ← text a[4]!, ← text a[5]!, ← a[6]!.getInt?, paths⟩
      if f = "read" then
        let (st, cfg, r') := readGlobal world g cfg r
        r := note (showConfig cfg) (note s!"read {status st}" r')
      else
        let (st, g', r') := updateGlobal world cfg g r
        g := g'; r := note (showConfig cfg) (note s!"update {status st}" r')
    else if f = "sys" then
      let argv ← (← c[1]!.getArr?).toList.mapM fun x => do pure ((← text x).getD [])
      let (n, o, r') := computeSysPath0 world argv r
      r := note (show1 o) (note s!"sys {n}" r')
    else
      let x ← text c[1]!
      let (e', g', r') := if f = "clear" then (let q := clear world g r; (End.returns, q.1, q.2)) else if f = "setpath" then setPath world x g r else if f = "sethome" then setPythonHome world x g r else setProgramName world x g r
      e := e'; g := g'
      r := match e with | .returns => note s!"{f} done" r' | .fatal a b => note s!"{f} fatal" (note s!"fatal {a} {b}" r')
    for t in fields g do r := note t r
    if e ≠ .returns then break
  pure (Json.mkObj [("ok", toJson r.log.reverse)])

end PyLean.CoreLibs.Pcf.Diff
