import PyLean.DiffCore
import PyLean.CoreLibs.Idl.Model

/-! Difftest of Idl, difftest/corelibs_idl.py. The answers of the stand-ins come in the order of the calls. -/

namespace PyLean.CoreLibs.Idl.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Info)
structure Ans where
  name : String
  obj : Option String
  num : Int
  exc : Option String
structure Out where
  log : List String
  rest : List Ans
abbrev D := St String Out
/-- What is known of an object: whether it is a str, a UnicodeEncodeError, one without a type, a definition, a module; its bytes -/
structure Known where
  isStr : Bool
  isEncode : Bool
  raw : Bool
  isDef : Bool
  isModule : Bool
  bytes : T
def s' (x : Option String) : String := x.getD "NULL"
def n' (x : Option Nat) : String := toString (x.getD 0)
def text (j : Json) : Except String (Option String) := do let t ← j.getStr?; pure (if t = "NULL" then none else some t)
def num (n : Nat) : Option Nat := if n = 0 then none else some n
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let answers ← (← arr (← get "answers")).mapM fun a => do let a ← a.getArr?; pure (⟨← a[0]!.getStr?, ← text a[1]!, ← a[2]!.getInt?, ← text a[3]!⟩ : Ans)
  let objs : List (String × Known) ← (← arr (← get "objs")).mapM fun p => do
    let p ← p.getArr?
    let k ← p[1]!.getArr?
    pure (← p[0]!.getStr?, ⟨← k[0]!.getBool?, ← k[1]!.getBool?, ← k[2]!.getBool?, ← k[3]!.getBool?, ← k[4]!.getBool?, (← k[5]!.getStr?).toList⟩)
  let known (o : String) : Known := ((objs.find? fun p => p.1 == o).map (·.2)).getD ⟨false, false, false, false, false, []⟩
  let flags ← (← get "flags").getInt?
  let ask (name : String) (args : List String) (s : D) : Ans × D :=
    let (a, rest) : Ans × List Ans := match s.out.rest with | a :: l => (a, l) | [] => (⟨name, none, 0, s.exc⟩, [])
    (a, { exc := a.exc, out := ⟨s.out.log ++ [s!"{name}({", ".intercalate args}) {s' s.exc}"], rest⟩ })
  let object (name : String) (args : List String) (s : D) : Option String × D := let r := ask name args s; (r.1.obj, r.2)
  let number (name : String) (args : List String) (s : D) : Int × D := let r := ask name args s; (r.1.num, r.2)
  let address (name : String) (args : List String) (s : D) : Option Nat × D := let r := ask name args s; (num r.1.num.toNat, r.2)
  let effect (name : String) (args : List String) (s : D) : D := (ask name args s).2
  let str (t : T) : String := String.ofList t
  let W : World String Out := {
    call := fun c s => match c with
      | .substring o a b => object "substring" [o, toString a, toString b] s
      | .encode o c => object "encode" [o, str c] s
      | .replace o a b => object "replace" [o, str [a], str [b]] s
      | .encodeFs o => object "encodefs" [o] s
      | .attr o t => object "attr" [o, str t] s
      | .defOf o => object "defof" [o] s
      | .text f l => object "text" (str f :: l.map str) s
      | .decodeLocale t e => object "decodelocale" [str t, str e] s
      | .str t => object "str" [str t] s
      | .decodeFs t => object "decodefs" [str t] s
    num := fun c s => match c with
      | .length o => number "length" [o] s
      | .findChar o ch a b d => number "findchar" [o, str [ch], toString a, toString b, toString d] s
      | .fstat f => number "fstat" [toString f] s
    eff := fun c s => match c with
      | .typeError t => effect "typeerror" [str t] s
      | .format f n => effect "format" [str f, str n] s
      | .fromCause f n => effect "fromcause" [str f, str n] s
      | .importError m n p => effect "importerror" [m, n, s' p] s
      | .drop o => effect "drop" [o] s
    utf8 := fun o s => address "utf8" [o] s
    swap := fun c s => address "swap" [n' c] s
    init := fun p s => object "init" [toString p] s
    flags := fun _ => flags
    dlopen := fun p f s => address "dlopen" [str p, toString f] s
    dlerror := fun s => let r := object "dlerror" [] s; (r.1.map fun o => (known o).bytes, r.2)
    dlsym := fun h n s => address "dlsym" [toString h, str n] s
    isStr := fun o => (known o).isStr
    isEncodeError := fun o => (known o).isEncode
    typeNull := fun o _ => (known o).raw
    isDef := fun o _ => (known o).isDef
    isModule := fun o _ => (known o).isModule
    bytes := fun o => (known o).bytes }
  let name ← (← get "name").getStr?
  let filename ← text (← get "filename")
  let origin ← (← get "origin").getNat?
  let i ← (← get "info").getArr?
  let pre ← i[6]!.getNat?
  let part : Part String := ⟨← text i[0]!, ← text i[1]!, ← text i[2]!, ← text i[3]!, ← text i[4]!, ← i[5]!.getNat?, if pre = 0 then none else some (pre == 2), num (← i[7]!.getNat?)⟩
  let info : Info String := ⟨part.filename, part.filenameEncoded, s' part.name, s' part.nameEncoded, s' part.path, part.origin, pre == 2, part.newcontext⟩
  let r ← (← get "res").getArr?
  let e ← r[3]!.getInt?
  let x ← text r[4]!
  let res : Res String := ⟨← text r[0]!, ← text r[1]!, ← r[2]!.getNat?, if e < 0 then none else some (e.toNat, x)⟩
  let kind ← (← get "kind").getNat?
  let texts ← (← arr (← get "texts")).mapM fun t => String.toList <$> t.getStr?
  let fp := num (← (← get "fp").getNat?)
  let p0 ← (← get "p0").getNat?
  let s : D := ⟨← text (← get "exc"), ⟨[], answers⟩⟩
  let pr (b : Option Bool) : String := match b with | none => "0" | some false => "1" | some true => "2"
  let showPart (i : Part String) : String := " ".intercalate [s' i.filename, s' i.filenameEncoded, s' i.name, s' i.nameEncoded, s' i.path, toString i.origin, pr i.nonascii, n' i.newcontext]
  let showInfo (i : Option (Info String)) : String := match i with
    | none => "None"
    | some i => showPart ⟨i.filename, i.filenameEncoded, some i.name, some i.nameEncoded, some i.path, i.origin, some i.nonascii, i.newcontext⟩
  let showRes (r : Res String) : String := " ".intercalate [s' r.definition, s' r.module, toString r.kind, match r.err with | none => "-1" | some e => toString e.1, s' (r.err.bind (·.2))]
  let inf (r : (Int × Option (Info String)) × D) : Option (String × String × D) := some (toString r.1.1, showInfo r.1.2, r.2)
  let t (n : Nat) : T := texts[n]?.getD []
  let r : Option (String × String × D) ← match fn with
    | "encoded" => pure (let r := encoded_ W name s; some (s' r.1.1, pr r.1.2, r.2))
    | "clear" => pure (let r := clear_ W part s; some ("None", showPart r.1, r.2))
    | "info" => pure (inf (info_ W name filename origin s))
    | "builtin" => pure (inf (builtin_ W name s))
    | "core" => pure (inf (core_ W name s))
    | "spec" => pure (inf (spec_ W name s))
    | "resclear" => pure (some ("None", showRes (resClear_ res), s))
    | "seterror" => pure (let r := setError_ res kind s; some ("None", showRes r.1, r.2))
    | "apply" => pure ((apply_ W res (t 0) s).map fun r => ("None", showRes r.1, r.2))
    | "shared" => pure (let r := shared_ W (t 0) (t 1) (t 2) fp s; some (n' r.1, "None", r.2))
    | "find" => pure ((find_ W (t 0) (t 1) info fp s).map fun r => (n' r.1, "None", r.2))
    | "hooks" => pure ((hooks_ W info fp s).map fun r => (toString r.1.1, n' r.1.2.1 ++ " " ++ n' r.1.2.2, r.2))
    | "run" => pure (let r := run_ W p0 info s; some (toString r.1.1, showRes r.1.2, r.2))
    | _ => throw s!"no function {fn}"
  let lines : List String := match r with
    | none => ["crash"]
    | some (a, b, s) => a :: b :: s' s.exc :: s.out.log
  return Json.mkObj [("ok", .arr (lines.toArray.map .str))]
end PyLean.CoreLibs.Idl.Diff
