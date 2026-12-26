import PyLean.DiffCore
import PyLean.PyGrammar.AstLib.Dump
import PyLean.PyGrammar.AstLib.LiteralEval
import PyLean.PyGrammar.AstLib.Segment
import PyLean.PyGrammar.AstLib.ExtSlice
import PyLean.PyGrammar.AstLib.AstMainDiff

/-! Difftest handler for the `Lib/ast.py` helpers on the object heap: `fn` starts with `astlib.`.

A heap is `{"classes": [...], "cells": [...]}`. The answer is the result and the heap after, in a
canonical form: atoms and tuples by value, the other objects by number (an input cell keeps its
index; a new one is numbered in the order a walk of the input cells, then of the result, meets
it), and a set's items sorted by their compressed JSON. -/

namespace PyLean.PyGrammar.AstLib

open Lean PyLean PyLean.Diff PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

def decExn (j : Json) : Except String Exn := do
  let mro : List String ← fromJson? (← field j "mro")
  return { mro, msg := ← getStr j "msg" }

def decRes {α : Type} (dec : Json → Except String α) (j : Json) : Except String (Res α) :=
  match j.getObjVal? "ok" with
  | .ok v => do return .ok (← dec v)
  | .error _ => do return .err (← decExn (← field j "err"))

def decF64 (j : Json) : Except String F64 := do return F64.ofBits (← j.getNat?)

def hexDigitVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- An `int` as `format(n, 'x')` with a sign (decimal strings are limited to 4300 digits). -/
def parseHexInt (s : String) : Int :=
  let go (t : String) : Nat := t.foldl (fun acc c => acc * 16 + hexDigitVal c) 0
  if s.startsWith "-" then -((go (s.drop 1).toString) : Int) else (go s : Int)

def toHexInt (n : Int) : String :=
  (if n < 0 then "-" else "") ++ String.ofList (Nat.toDigits 16 n.natAbs)

def decCell (j : Json) : Except String Cell := do
  let a ← j.getArr?
  let k ← a[0]!.getStr?
  match k with
  | "none" => return .none
  | "ell" => return .ellipsis
  | "bool" => return .bool (← a[1]!.getBool?)
  | "int" => return .int (parseHexInt (← a[1]!.getStr?))
  | "float" => return .float (← decF64 a[1]!)
  | "complex" => return .complex (← decF64 a[1]!) (← decF64 a[2]!)
  | "str" => return .str (← fromJson? a[1]!)
  | "bytes" => return .bytes (← fromJson? a[1]!)
  | "list" => return .list (← fromJson? a[1]!)
  | "tuple" => return .tuple (← fromJson? a[1]!)
  | "set" => return .set (← fromJson? a[1]!)
  | "dict" => do
    let kvs ← (← a[1]!.getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      return ((← q[0]!.getNat?), (← q[1]!.getNat?))
    return .dict kvs
  | "obj" => do
    let attrs ← (← a[2]!.getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      return ((← q[0]!.getStr?), (← q[1]!.getNat?))
    return .obj (← a[1]!.getNat?) attrs (← decRes (fun v => fromJson? v) a[3]!)
      (← decRes (fun v => v.getBool?) a[4]!)
  | _ => throw s!"bad cell {k}"

def decFT (s : String) : FType :=
  if s == "list" then .list else if s == "ctx" then .ctx else .other

def decOptStrs (j : Json) : Except String (Option (List String)) :=
  if j.isNull then .ok none else do return some (← fromJson? j)

def decCmpOut (j : Json) : Except String CmpOut := do
  match ← getStr j "k" with
  | "ret" => return .ret (← getNat j "r")
  | "ni" => return .notImpl
  | _ => return .raise (← decExn (← field j "e"))

/-- An optional `"eq"`/`"ne"` member: `null` or absent for `object`'s method. -/
def decCmpDef (j : Json) (k : String) : Except String (Option CmpDef) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok d =>
    if d.isNull then .ok none else do
      let cs ← (← (← field d "cases").getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return (((← q[0]!.getNat?), (← q[1]!.getNat?)), ← decCmpOut q[2]!)
      return some { cases := cs, dflt := ← decCmpOut (← field d "dflt") }

def decIterOut (j : Json) : Except String IterOut := do
  let items : List Nat ← fromJson? (← field j "items")
  let ej ← field j "err"
  let err ← if ej.isNull then pure none else do pure (some (← decExn ej))
  return { items, err }

/-- An optional `"iter"` member: `null` or absent for a class whose instances are not iterable. -/
def decIterDef (j : Json) : Except String (Option IterDef) :=
  match j.getObjVal? "iter" with
  | .error _ => .ok none
  | .ok d =>
    if d.isNull then .ok none else do
      let cs ← (← (← field d "cases").getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return ((← q[0]!.getNat?), ← decIterOut q[1]!)
      return some { cases := cs, dflt := ← decIterOut (← field d "dflt") }

/-- An optional `"index"` member: `null` or absent for a class without `__index__`. -/
def decIdxDef (j : Json) : Except String (Option IdxDef) :=
  match j.getObjVal? "index" with
  | .error _ => .ok none
  | .ok d =>
    if d.isNull then .ok none else do
      let out (o : Json) : Except String IdxOut := do
        if (← getStr o "k") == "ret" then return .ret (← getNat o "r")
        else return .raise (← decExn (← field o "e"))
      let cs ← (← (← field d "cases").getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return ((← q[0]!.getNat?), ← out q[1]!)
      return some { cases := cs, dflt := ← out (← field d "dflt") }

/-- An optional `"rmul"` member: `null` or absent for a class with neither `__mul__` nor `__rmul__`. -/
def decRMulDef (j : Json) : Except String (Option RMulDef) :=
  match j.getObjVal? "rmul" with
  | .error _ => .ok none
  | .ok d =>
    if d.isNull then .ok none else do
      let out (o : Json) : Except String RMulOut := do
        match ← getStr o "k" with
        | "str" => return .str (← fromJson? (← field o "s"))
        | "ni" => return .notImpl
        | _ => return .raise (← decExn (← field o "e"))
      let cs ← (← (← field d "cases").getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return ((← q[0]!.getNat?), ← out q[1]!)
      return some { cases := cs, dflt := ← out (← field d "dflt") }

def decCls (j : Json) : Except String Cls := do
  let ftj ← field j "ft"
  let ft ← if ftj.isNull then pure none else do
    let xs ← ftj.getArr?
    pure (some (← xs.toList.mapM fun p => do
      let q ← p.getArr?
      return ((← q[0]!.getStr?), decFT (← q[1]!.getStr?))))
  let ca ← (← (← field j "ca").getArr?).toList.mapM fun p => do
    let q ← p.getArr?
    return ((← q[0]!.getStr?), (← q[1]!.getNat?))
  let props ← (← (← field j "props").getArr?).toList.mapM fun p => do
    let q ← p.getArr?
    let d := q[1]!
    let g ← decExn (← field d "get")
    let st ← decExn (← field d "set")
    let dl ← decExn (← field d "del")
    let p : DProp := ⟨g, st, dl⟩
    return ((← q[0]!.getStr?), p)
  let name ← getStr j "name"
  let mro : List String ← fromJson? (← field j "mro")
  let fs ← decOptStrs (← field j "fields")
  let ats ← decOptStrs (← field j "attributes")
  let unhash := match j.getObjVal? "unhash" with
    | .ok b => (b.getBool?).toOption.getD false
    | .error _ => false
  return { name, mro, fields := fs, attributes := ats, fieldTypes := ft, clsAttrs := ca, props,
           eq := ← decCmpDef j "eq", ne := ← decCmpDef j "ne", unhash, iter := ← decIterDef j,
           index := ← decIdxDef j, rmul := ← decRMulDef j,
           fq := match j.getObjVal? "fq" with
             | .ok v => (v.getStr?).toOption
             | .error _ => none }

def decHeap (j : Json) : Except String Heap := do
  let cls ← (← (← field j "classes").getArr?).toList.mapM decCls
  let cells ← (← (← field j "cells").getArr?).toList.mapM decCell
  let hashes ← match j.getObjVal? "hashes" with
    | .error _ => pure []
    | .ok hj => (← hj.getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return ((← q[0]!.getNat?), parseHexInt (← q[1]!.getStr?))
  let setIns ← match j.getObjVal? "setins" with
    | .error _ => pure []
    | .ok sj => (← sj.getArr?).toList.mapM fun p => do
        let q ← p.getArr?
        return ((← q[0]!.getNat?), ← fromJson? q[1]!)
  return { cells, classes := cls, hashes, setIns }

/-! ## Canonical output -/

structure CanonSt where
  fresh : List Ref
  deriving Inhabited

def F64.j (x : F64) : Json := toJson x.bits

/-- A value: atoms and tuples inline, other objects by number. `n0` is the input size; new
objects get numbers from `n0` in the order they are met. -/
partial def encVal (h : Heap) (n0 : Nat) (r : Ref) : StateM CanonSt Json := do
  match h.get r with
  | .none => return Json.arr #["none"]
  | .ellipsis => return Json.arr #["ell"]
  | .bool b => return Json.arr #["bool", toJson b]
  | .int n => return Json.arr #["int", toJson (toHexInt n)]
  | .float x => return Json.arr #["float", F64.j x]
  | .complex a b => return Json.arr #["complex", F64.j a, F64.j b]
  | .str s => return Json.arr #["str", toJson s]
  | .bytes s => return Json.arr #["bytes", toJson s]
  | .tuple xs => do
    let vs ← xs.mapM (encVal h n0)
    return Json.arr #["tuple", Json.arr vs.toArray]
  | _ =>
    if r < n0 then return Json.arr #["ref", toJson r]
    let st ← get
    match st.fresh.idxOf? r with
    | some i => return Json.arr #["ref", toJson (n0 + i)]
    | none =>
      set { st with fresh := st.fresh ++ [r] }
      return Json.arr #["ref", toJson (n0 + st.fresh.length)]

def sortJ (xs : List Json) : List Json :=
  (xs.map fun x => (x.compress, x)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.map (·.2)

/-- The contents of a container or object. -/
def encBody (h : Heap) (n0 : Nat) (r : Ref) : StateM CanonSt Json := do
  match h.get r with
  | .list xs => return Json.arr #["list", Json.arr (← xs.mapM (encVal h n0)).toArray]
  | .set xs => return Json.arr #["set", Json.arr (sortJ (← xs.mapM (encVal h n0))).toArray]
  | .dict kvs => do
    let ps ← kvs.mapM fun (k, v) => do return Json.arr #[← encVal h n0 k, ← encVal h n0 v]
    return Json.arr #["dict", Json.arr ps.toArray]
  | .obj c attrs _ _ => do
    let ps ← attrs.mapM fun (k, v) => do return Json.arr #[toJson k, ← encVal h n0 v]
    return Json.arr #["obj", toJson c, Json.arr ps.toArray]
  | _ => encVal h n0 r

/-- Bodies of the new objects, in order, until no new one appears. -/
partial def freshBodies (h : Heap) (n0 : Nat) (i : Nat) (acc : Array Json) : StateM CanonSt (Array Json) := do
  let st ← get
  match st.fresh[i]? with
  | none => return acc
  | some r => freshBodies h n0 (i + 1) (acc.push (← encBody h n0 r))

/-- `{"res": v, "heap": [input cells after], "fresh": [new objects]}`. -/
def canon (h : Heap) (n0 : Nat) (res : Json → StateM CanonSt Json) : Json :=
  let m : StateM CanonSt Json := do
    let cells ← (List.range n0).mapM (encBody h n0)
    let r ← res Json.null
    let fr ← freshBodies h n0 0 #[]
    return Json.mkObj [("res", r), ("heap", Json.arr cells.toArray), ("fresh", Json.arr fr)]
  (m.run default).1

def encExnJ (e : Exn) : Json := Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def okJ (j : Json) : Json := Json.mkObj [("ok", j)]

/-- Encode an outcome: an exception, or the canonical heap with the result. -/
def outcome {α : Type} (n0 : Nat) (r : Except Exn (Heap × α)) (enc : Heap → α → StateM CanonSt Json) : Json :=
  match r with
  | .error e => encExnJ e
  | .ok (h, v) => okJ (canon h n0 fun _ => enc h v)

def encOptRef (h : Heap) (n0 : Nat) : Option Ref → StateM CanonSt Json
  | none => return Json.arr #["none"]
  | some r => encVal h n0 r

def encRefs (h : Heap) (n0 : Nat) (xs : List Ref) : StateM CanonSt Json := do
  return Json.arr (← xs.mapM (encVal h n0)).toArray

def decVisitor (j : Json) : Except String Visitor := do
  let ms ← (← (← field j "meths").getArr?).toList.mapM fun p => do
    let q ← p.getArr?
    let name ← q[0]!.getStr?
    let b := q[1]!
    let k ← getStr b "k"
    let ml : MLook ← match k with
      | "raises" => pure (.raises (← decExn (← field b "e")))
      | "ret" => pure (.found (.ret (← getNat b "r")))
      | "retnone" => pure (.found .retNone)
      | "raise" => pure (.found (.raise (← decExn (← field b "e"))))
      | "generic" => pure (.found .generic)
      | _ => pure (.found (.genericThen (← getNat b "r")))
    return (name, ml)
  return { meths := ms, transformer := ← getBool j "transformer" }

def decTheme (j : Json) : Except String Theme := do
  let g (k : String) : Except String (List Nat) := do fromJson? (← field j k)
  return ⟨← g "node", ← g "field", ← g "attribute", ← g "string", ← g "number", ← g "keyword",
    ← g "reset"⟩

/-- Move the references of a cell encoded for position `off` to position `p`. -/
def shiftCell (off p : Nat) : Cell → Cell
  | .list xs => .list (xs.map fun r => r - off + p)
  | .tuple xs => .tuple (xs.map fun r => r - off + p)
  | .set xs => .set (xs.map fun r => r - off + p)
  | .dict kvs => .dict (kvs.map fun (k, v) => (k - off + p, v - off + p))
  | .obj c attrs rp tr => .obj c (attrs.map fun (k, v) => (k, v - off + p)) rp tr
  | c => c

/-- The `compile` stand-in of a `literal_eval` case: what the real `compile` returns for the
source text the case names, with the arguments `parse(src, mode='eval')` passes (`'<unknown>'`,
`'eval'`, `PyCF_ONLY_AST`, `-1`, `-1`, `None`): the cells of the tree appended to the heap (the
`Expression` first), or the exception. Any other call is a model error (`MISSING`). -/
def decLitCompile (j : Json) : Except String Compile := do
  let pj ← field j "parse"
  let missing : Except Exn (Heap × Ref) := .error (excOf "MISSING" "")
  if pj.isNull then return fun _ _ _ _ _ _ _ _ => missing
  let src : List Nat ← fromJson? (← field pj "src")
  let res : Heap → Except Exn (Heap × Ref) ← match pj.getObjVal? "err" with
    | .ok e => do let e ← decExn e; pure fun _ => .error e
    | .error _ => do
      let cells ← (← (← field pj "cells").getArr?).toList.mapM decCell
      let off ← getNat pj "off"
      pure fun h => .ok ({ h with cells := h.cells ++ cells.map (shiftCell off h.cells.length) },
        h.cells.length)
  return fun h s fn m fl fv o md =>
    if h.get s == .str src && h.get fn == .str (cps "<unknown>") && h.get m == .str (cps "eval") &&
        fl == pyCFOnlyAst && h.get fv == .int (-1) && h.get o == .int (-1) && h.get md == .none then
      res h
    else missing

/-- The `compile` stand-in of a `parse` case: it returns a new tuple of what it was given, or
raises the case's exception. -/
def decCompile (j : Json) : Except String Compile := do
  let cj ← field j "compile"
  if cj.isNull then
    return fun h s fn m fl fv o md =>
      let (h, k) := h.alloc (.int fl)
      .ok (h.alloc (.tuple [s, fn, m, k, fv, o, md]))
  else
    let e ← decExn cj
    return fun _ _ _ _ _ _ _ _ => .error e

def fuel : Nat := 100000

/-- `list(iter_fields(n))` through `ifNext`. -/
def drainIF (h : Heap) : Nat → IFGen → Except Exn (List (String × Ref))
  | 0, _ => .error fuelExn
  | f + 1, g => match ifNext h g with
    | .error e => .error e
    | .ok none => .ok []
    | .ok (some (x, g')) => do return x :: (← drainIF h f g')

/-- `list(iter_child_nodes(n))` through `icNext`. -/
def drainIC (h : Heap) : Nat → ICGen → Except Exn (List Ref)
  | 0, _ => .error fuelExn
  | f + 1, g => match icNext h g with
    | .error e => .error e
    | .ok none => .ok []
    | .ok (some (x, g')) => do return x :: (← drainIC h f g')

def withH {α : Type} (h : Heap) (r : Except Exn α) : Except Exn (Heap × α) := r.map fun v => (h, v)

def encStr (s : List Nat) : StateM CanonSt Json := return toJson s

def run (fn : String) (j : Json) : Except String Json := do
  let h ← decHeap (← field j "heap")
  let n0 := h.cells.length
  let a ← (← field j "args").getArr?
  let arg (i : Nat) : Except String Nat := a[i]!.getNat?
  match fn with
  | "astlib.iter_fields" =>
    return outcome n0 (withH h (drainIF h fuel (.fresh (← arg 0)))) fun h xs => do
      return Json.arr (← xs.mapM fun (k, v) => do return Json.arr #[toJson k, ← encVal h n0 v]).toArray
  | "astlib.iter_child_nodes" =>
    return outcome n0 (withH h (drainIC h fuel (.fresh (← arg 0)))) fun h xs => encRefs h n0 xs
  | "astlib.walk" =>
    return outcome n0 (withH h (walkAll h fuel [← arg 0])) fun h xs => encRefs h n0 xs
  | "astlib.copy_location" =>
    return outcome n0 (copyLocation h (← arg 0) (← arg 1)) fun h r => encVal h n0 r
  | "astlib.fix_missing_locations" =>
    return outcome n0 (fixMissing fuel h (← arg 0)) fun h r => encVal h n0 r
  | "astlib.increment_lineno" =>
    return outcome n0 (incrementLineno fuel h (← arg 0) (← arg 1)) fun h r => encVal h n0 r
  | "astlib.get_docstring" =>
    return outcome n0 (getDocstring h (← arg 0) (← arg 1)) fun h r => encOptRef h n0 r
  | "astlib.get_source_segment" =>
    let src : List Nat ← fromJson? (← field j "src")
    return outcome n0 (withH h (getSourceSegment h src (← arg 0) (← arg 1))) fun _ r =>
      match r with
      | none => return Json.arr #["none"]
      | some s => return Json.arr #["str", toJson s]
  | "astlib.splitlines" =>
    let src : List Nat ← fromJson? (← field j "src")
    let mj ← field j "maxlines"
    let m ← if mj.isNull then pure none else do pure (some (← mj.getInt?))
    return okJ (Json.mkObj [("lines", toJson (splitlinesNoFF src m))])
  | "astlib.compare" =>
    return outcome n0 (withH h (compare fuel h (← arg 0) (← arg 1) (← arg 2))) fun _ b => return toJson b
  | "astlib.visit" =>
    let V ← decVisitor (← field j "visitor")
    return outcome n0 (visit fuel V h (← arg 0)) fun h r => encOptRef h n0 r
  | "astlib.literal_eval" =>
    let C ← decLitCompile j
    return outcome n0 (literalEval C fuel h (← arg 0)) fun h r => encVal h n0 r
  | "astlib.dump" =>
    let t ← decTheme (← field j "theme")
    let st : BinOpState := if ← getBool j "warm" then .warm else .cold
    return outcome n0 (withH h (dump st t fuel h (← arg 0) (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5)))
      fun _ s => encStr s
  | "astlib.extslice" =>
    let kw ← (← (← field j "kw").getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      return ((← q[0]!.getStr?), (← q[1]!.getNat?))
    return outcome n0 (extSliceNew (← getNat j "T") (← getNat j "L") h (← arg 0) kw)
      fun h r => encVal h n0 r
  | "astlib.parse" =>
    let C ← decCompile j
    return outcome n0 (parse C fuel h (← arg 0) (← arg 1) (← arg 2) (← arg 3) (← arg 4) (← arg 5) (← arg 6))
      fun h r => encVal h n0 r
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "astlib." then some (run fn j) else AstMain.runMain fn j

end PyLean.PyGrammar.AstLib
