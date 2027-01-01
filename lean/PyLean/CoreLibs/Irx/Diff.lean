import PyLean.DiffCore
import PyLean.CoreLibs.Irx.Model

/-! Difftest of Irx, difftest/corelibs_irx.py -/

namespace PyLean.CoreLibs.Irx.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Ixc (Val Base)
/-- The state outside: what was called, and m_size of each definition -/
structure Out where
  log : List String
  seen : List String
  size : Nat → Int
/-- An object is its label. -/
abbrev D := St String Out
/-- An answer of a stand-in: an object, a number, an exception that it sets (or "-" when it clears the one that is set), a definition that it changes, and the rest -/
structure Ans where
  obj : Option String
  num : Int
  exc : Option String
  touch : Option (Nat × Base String × Int)
  more : Json
def s' (x : Option String) : String := x.getD "NULL"
def n' (x : Option Nat) : String := toString (x.getD 0)
def text (j : Json) : Except String (Option String) := match j with | .null => pure none | x => some <$> x.getStr?
def num (n : Nat) : Option Nat := if n = 0 then none else some n
def base (a : Array Json) (i : Nat) : Except String (Base String) := do pure ⟨num (← a[i]!.getNat?), ← a[i + 1]!.getInt?, ← text a[i + 2]!⟩
def val (j : Json) : Except String (Option (Val String)) := match j with
  | .null => pure none
  | j => do
    let a ← j.getArr?
    pure (some ⟨← a[0]!.getNat?, num (← a[1]!.getNat?), ← a[2]!.getInt?, (← text a[3]!).map fun x => (x, 0), ← a[4]!.getNat?⟩)
def showVal (v : Option (Val String)) : String := match v with | none => "None" | some v => s!"[{v.definition}, {n' v.mInit}, {v.mIndex}, {v.origin}]"
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let answers : List (String × Array Ans) ← (← arr (← get "answers")).mapM fun p => do
    let p ← p.getArr?
    let l ← (← arr p[1]!).mapM fun a => do
      let a ← a.getArr?
      let touch ← match a[3]! with
        | .null => pure none
        | t => do let t ← t.getArr?; pure (some (← t[0]!.getNat?, ← base t 1, ← t[4]!.getInt?))
      pure (⟨← text a[0]!, ← a[1]!.getInt?, ← text a[2]!, touch, a[4]!⟩ : Ans)
    pure (← p[0]!.getStr?, l.toArray)
  let bases ← (← arr (← get "bases")).mapM fun b => do let b ← b.getArr?; pure (← base b 0, ← b[3]!.getInt?)
  let verbose ← (← arr (← get "verbose")).mapM fun x => x.getInt?
  let lengths ← (← arr (← get "lengths")).mapM fun x => x.getInt?
  let token ← (← get "token").getBool?
  let defOf ← (← get "defof").getNat?
  let cdict ← text (← get "cdict")
  let ask (name : String) (args : List String) (s : D) : Ans × D :=
    let l := ((answers.find? fun p => p.1 == name).map (·.2)).getD #[]
    let a := l[min (s.out.seen.count name) (l.size - 1)]?.getD ⟨none, 0, none, none, .null⟩
    let line := s!"{name}({", ".intercalate args}) @{s.thread.id} {s' s.cur}"
    (a, { s with
      exc := fun n => if n = s.thread.id then (match a.exc with | none => s.exc n | some "-" => none | some e => some e) else s.exc n
      base := match a.touch with | none => s.base | some (d, b, _) => fun n => if n = d then b else s.base n
      out := { log := s.out.log ++ [line], seen := name :: s.out.seen, size := match a.touch with | none => s.out.size | some (d, _, z) => fun n => if n = d then z else s.out.size n } })
  let object (name : String) (args : List String) (s : D) : Option String × D := let r := ask name args s; (r.1.obj, r.2)
  let number (name : String) (args : List String) (s : D) : Int × D := let r := ask name args s; (r.1.num, r.2)
  let effect (name : String) (args : List String) (s : D) : D := (ask name args s).2
  let address (name : String) (args : List String) (s : D) : Option Nat × D := let r := ask name args s; (num r.1.num.toNat, r.2)
  let cls : Cls → String := fun c => match c with | .systemError => "SystemError" | .importError => "ImportError"
  let str (t : T) : String := String.ofList t
  let fields (i : Info String) : List String := [s' i.filename, s' i.filenameEncoded, i.name, i.nameEncoded, i.path, toString i.origin, toString i.nonascii, n' i.newcontext]
  let value (r : Ans × D) : Option (Val String) × D := ((val r.1.more).toOption.join, r.2)
  let W : World String Out := {
    main := 0
    call := fun c s => match c with
      | .addModule t n => object "addmodule" [toString t.id, n] s
      | .moduleDict m => object "moduledict" [m] s
      | .fromDef d sp => object "fromdef" [toString d, sp] s
      | .fromSlots d sp => object "fromslots" [toString d, sp] s
      | .copy o => object "copy" [o] s
      | .internText t => object "interntext" [toString t] s
    num := fun c s => match c with
      | .indexSet i n m => number "indexset" [toString i, toString n, m] s
      | .indexClear i n => number "indexclear" [toString i, toString n] s
      | .setItem m n v => number "setitem" [m, n, v] s
      | .delItem m n => number "delitem" [m, n] s
      | .dictUpdate a b => number "update" [a, b] s
      | .addObject m t v => number "addobject" [m, str t, v] s
      | .allowed n => number "allowed" [n' n] s
    eff := fun c s => match c with
      | .format c t o => effect "format" [cls c, str t, o] s
      | .error c t => effect "error" [cls c, str t] s
      | .badCall n => effect "badcall" [toString n] s
      | .print => effect "print" ["0"] s
      | .unraisable t => effect "unraisable" [str t] s
      | .applyError e n => effect "applyerror" [toString e.1, s' e.2, n' n] s
      | .stderr t a b => effect "stderr" [str t, a, b] s
      | .threadClear t => effect "threadclear" [toString t.id] s
      | .threadSwap t => effect "swap" [toString t.id] s
      | .threadDelete t => effect "threaddelete" [toString t.id] s
      | .drop o => effect "drop" [o] s
      | .setToken m n => { s with out := { s.out with log := s.out.log ++ [s!"token({m}, {n})"] } }
      | .cacheDelete a b => effect "cachedelete" [a, b] s
    newThread := fun i w s => address "newthread" [toString i, toString w] s
    utf8 := fun o s => address "utf8" [o] s
    runInit := fun p i s =>
      let r := ask "runinit" (toString p :: fields i) s
      let n := (r.1.more.getNat?).toOption.getD 0
      (if r.1.num = -1 then .failed (n, r.1.obj) else if r.1.num = 2 then .multi n else .single (s' r.1.obj) n, r.2)
    export' := fun p s => address "export" [toString p] s
    intern := fun i o s => let r := object "intern" [toString i, o] s; (s' r.1, r.2)
    cacheGet := fun a b s => value (ask "cacheget" [a, b] s)
    cacheSet := fun a b d f i m o g s => value (ask "cacheset" [a, b, toString d, n' f, toString i, s' m, toString o, toString g] s)
    cachedDict := fun v a b _ => cdict.map fun c => s!"{c} {v.mIndex} {a} {b}"
    modules := fun i _ => s!"modules{i}"
    verbose := fun i _ => verbose[i]!
    indexOk := fun i n _ => 0 < n ∧ n < lengths[i]!
    size := fun n s => s.size n
    isMemoryError := fun o => o.startsWith "MemoryError"
    isModule := fun o => o.startsWith "mod"
    hasToken := fun _ _ => token
    defOf := fun _ _ => num defOf
    bytes := fun o => if o = "enc" then 77 else 78 }
  let threads := [0, 0, 1, 2]
  let thread (n : Nat) : Thread := ⟨n, threads[n]!⟩
  let excs ← (← arr (← get "excs")).mapM text
  let s : D := ⟨fun n => (excs[n]?).join, thread (← (← get "now").getNat?), fun n => ((bases[n]?).map (·.1)).getD ⟨none, 0, none⟩, ⟨[], [], fun n => ((bases[n]?).map (·.2)).getD 0⟩⟩
  let t := thread (← (← get "t").getNat?)
  let i ← (← get "info").getArr?
  let info : Info String := ⟨← text i[0]!, ← text i[1]!, ← i[2]!.getStr?, ← i[3]!.getStr?, ← i[4]!.getStr?, ← i[5]!.getNat?, ← i[6]!.getBool?, num (← i[7]!.getNat?)⟩
  let v := (← val (← get "v")).getD ⟨1, none, 1, none, 3⟩
  let mod := s' (← text (← get "m"))
  let given ← text (← get "modules")
  let f ← (← get "f").getNat?
  let single ← match ← get "single" with
    | .null => pure none
    | u => do let u ← u.getArr?; pure (some (⟨num (← u[0]!.getNat?), ← u[1]!.getInt?, ← text u[2]!, ← u[3]!.getNat?, ← u[4]!.getBool?⟩ : Update String))
  let d ← (← get "d").getNat?
  let obj (r : Option String × D) : Option (String × D) := some (s' r.1, r.2)
  let nr (r : Int × D) : Option (String × D) := some (toString r.1, r.2)
  let r : Option (String × D) ← match fn with
    | "switchto" => pure (let r := switchTo_ W t s; some (n' (r.1.map (·.id)), r.2))
    | "switchback" => pure (some ("None", switchBack_ W t (thread f) given s))
    | "update" => pure ((update_ W t info.path info.name d single s).map fun r => (showVal r.1, r.2))
    | "finish" => pure (nr (finish_ W t mod v info.name given s))
    | "reload" => pure ((reload_ W t v info s).bind obj)
    | "find" => pure ((find_ W t info s).map fun r => (s' r.1.1 ++ " " ++ showVal r.1.2, r.2))
    | "modexport" => pure (obj (modexport_ W f info "spec" s))
    | "run" => pure ((run_ W t f info "spec" "modules9" s).bind obj)
    | "clearsingle" => pure (nr (clearSingle_ W d info.name info.path s))
    | "clearextension" => pure (nr (clearExtension_ W info.name info.path s))
    | "fixup" => pure ((fixup_ W t mod [115, 121, 115] given s).bind nr)
    | _ => throw s!"no function {fn}"
  let lines : List String := match r with
    | none => ["crash"]
    | some (a, s) => [a, s!"@{s.thread.id}"] ++ ([1, 2, 3, 9].map fun n => s' (s.exc n)) ++ ([1, 2, 3].map fun n => let b := s.base n; s!"[{n' b.mInit}, {b.mIndex}, {s' b.mCopy}]") ++ s.out.log
  return Json.mkObj [("ok", .arr (lines.toArray.map .str))]
end PyLean.CoreLibs.Irx.Diff
