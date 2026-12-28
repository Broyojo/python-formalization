import PyLean.CoreLibs.TraceMod.HookDiff
import PyLean.CoreLibs.SymMod.Model

/-! `sym.*` cases, see difftest/corelibs_symtable.py. -/

namespace PyLean.CoreLibs.SymMod
open Lean PyLean.Diff PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Wd jwd jdict pdict)

partial def jraw (j : Json) : J Raw := do match ← jl j with
  | [k, n, t, i, l, e, s, c] => return .mk (← k.getNat?) (← jt n) (← t.getInt?) (← i.getInt?) (← l.getInt?) (← e.getInt?) (← jdict jt (·.getNat?) s) (← (← jl c).mapM jraw)
  | _ => throw "raw"
def pspaces : Spaces → Json | .unit => .null | .list l => toJson l
def psym (s : Sym) : Json := .arr #[pt s.name, toJson s.flags, toJson s.scope, pspaces s.spaces, .bool s.moduleScope]
def pbools (l : List Bool) : Json := .arr (l.map Json.bool).toArray
def ptexts (l : List Txt) : Json := .arr (l.map pt).toArray
def ptype (t : TableType) : Json := pt t.value
def opt (f : List Txt → Json) : Option (List Txt) → Json | none => .null | some l => f l
def ptab (t : Tab Nat) : Json := .arr #[pt t.cls.name, toJson t.raw.key, toJson t.file, pdict pt (fun n : Nat => toJson n) t.symbols, .arr ([t.params, t.locals, t.globals, t.nonlocals, t.frees, t.cells, t.methods].map (opt ptexts)).toArray]
def pheap (h : Heap Nat) : Json := .arr #[.arr (h.tabs.map ptab).toArray, .arr (h.syms.map psym).toArray]
/-- One call on the object `i` of the heap; the answer, and the heap and the outside afterwards -/
def call (N : Names Nat) (raws : List Raw) (base : Nat) (op : Json) (h : Heap Nat) (w : Wd) : J (Json × Heap Nat × Wd) := do
  let f ← getStr op "op"
  let nums (l : List Nat) : Json := toJson l
  if f == "table" then
    let some r := raws[← (← field op "raw").getNat?]? | throw "raw"
    let r := make N r (← (← field op "file").getNat?) h
    return (pres (fun i : Nat => toJson i) r.1, r.2, w)
  if f == "symtable" then
    let some r := raws[← (← field op "raw").getNat?]? | throw "raw"
    let csym (code : Nat) (file : Nat) (mode : Nat) (m : Option Nat) (w : Wd) := w.val #["csym", toJson code, toJson file, toJson mode, toJson m] r
    let (code, file, mode) := (← (← field op "code").getNat?, ← (← field op "file").getNat?, ← (← field op "mode").getNat?)
    let module ← jopt (·.getNat?) (← field op "module")
    let r := if (op.getObjVal? "short").toOption.isSome then symtable N csym code file mode (s := (h, w)) else symtable N csym code file mode module (h, w)
    return (pres (fun i : Nat => toJson i) r.1, r.2.1, r.2.2)
  let i ← (← field op "i").getNat?
  if i < base then return ("none", h, w)
  let some t := h.tabs[i]? | return ("none", h, w)
  if ["match", "params", "locals", "globals", "nonlocals", "frees", "cells"].contains f && t.cls != cFunction || f == "methods" && t.cls != cClass then return ("none", h, w)
  let put (t : Tab Nat) (h : Heap Nat) : Heap Nat := { h with tabs := h.tabs.set i t }
  let q (g : Tab Nat → R (List Txt) × Tab Nat) : J (Json × Heap Nat × Wd) := let r := g t; return (pres ptexts r.1, put r.2 h, w)
  match f with
  | "look" =>
    let a ← match ← jl (← field op "name") with
      | [k, v] => (do if k == "t" then return Arg.txt (← jt v) else if k == "o" then return Arg.obj (← v.getNat?) else return Arg.bad (tx "Unhashable") (← jtold v))
      | _ => throw "name"
    let r := lookup N t a h
    return (pres (fun n : Nat => toJson n) r.1, put r.2.1 r.2.2, w)
  | "symbols" => let r := getSymbols N t h; return (pres nums r.1, put r.2.1 r.2.2, w)
  | "children" => let r := getChildren N t h; return (pres nums r.1, r.2, w)
  | "check" => let r := checkChildren N t (← jt (← field op "name")) h; return (pres nums r.1, r.2, w)
  | "simple" => return (.arr #[pres pt (tabRepr N t), pres ptype (getType t.raw), toJson (getId t), pt (getName t), toJson (getLineno t), pbools [isOptimized t, isNested t, hasChildren t], ptexts (getIdentifiers t)], h, w)
  | "match" => return (pres ptexts (identsMatching t (· &&& (← (← field op "mask").getNat?))), h, w)
  | "params" => q getParameters | "locals" => q getLocals | "globals" => q getGlobals | "nonlocals" => q getNonlocals | "frees" => q getFrees | "cells" => q getCells
  | "methods" =>
    let r := getMethods (fun a b n w => w.val #["warn", pt a, pt b, toJson n] ()) t w
    return (pres ptexts r.1, put r.2.1 h, r.2.2)
  | _ => throw f
def handler : Handler := fun fn j => some do
  let ok (l : List Json) : J Json := return Json.mkObj [("ok", .arr l.toArray)]
  match fn with
  | "symbol" =>
    let ns ← jopt (fun l => do (← jl l).mapM (·.getNat?)) (← field j "spaces")
    let name ← jt (← field j "name")
    let flags ← (← field j "flags").getNat?
    let s ← (do match j.getObjVal? "top" with | .ok b => return symInit name flags ns (← b.getBool?) | .error _ => return match ns with | none => symInit name flags | some _ => symInit name flags ns)
    ok [psym s, pt s.scopeStr, ptexts s.flagsStr, pt s.repr, pt s.getName, pbools [s.isReferenced, s.isParameter, s.isTypeParameter, s.isGlobal, s.isNonlocal, s.isDeclaredGlobal, s.isLocal, s.isAnnotated, s.isFree, s.isCell,
      s.isFreeClass, s.isImported, s.isAssigned, s.isCompIter, s.isCompCell, s.isNamespace], pspaces s.getNamespaces, pres (fun n : Nat => toJson n) s.getNamespace, toJson (getScope flags)]
  | "calls" =>
    let raws ← (← jl (← field j "raws")).mapM jraw
    let bad ← jopt jtold (← field j "badhash")
    let badfmt ← jopt jtold (← field j "badfmt")
    let N : Names Nat := ⟨fun f => if f = 9 then bad else none, fun f => if f = 8 then (match badfmt with | some e => .error e | none => .ok (tx "eight")) else .ok (tx s!"file{f}")⟩
    let mut h : Heap Nat := factoryInit {}
    let mut w ← jwd j
    let mut out : Array Json := #[]
    let mut base := 0
    for op in ← jl (← field j "ops") do
      if (← getStr op "op") == "drop" then
        base := h.tabs.length; h := (List.range h.tabs.length).foldl release h; out := out.push .null; continue
      let (a, h', w') ← call N raws base op h w
      out := out.push a; h := h'; w := w'
    ok [.arr out, pheap h, .arr w.log]
  | "main" =>
    let tables ← (← jl (← field j "tables")).mapM jraw
    let P : Prog Wd := ⟨fun w => w.val #["stdin"] 0, fun n m w => w.val #["open", pt n, pt m] 1, fun _ w => w.val #["read"] 1, fun _ w => w.val #["close"] (),
      fun s n m o w =>
        let k := (w.log.filter fun e => match e with | .arr a => a.toList.head? == some (Json.str "csym") | _ => false).size
        match tables[k]? with
        | some r => w.val #["csym", toJson s, pt n, pt m, .bool o.isNone] r
        | none => (.error lost, w),
      fun t w => w.val #["print", pt t] ()⟩
    let r := main P (← (← jl (← field j "args")).mapM jt) ({}, ← jwd j)
    ok [pres unit r.1, .arr r.2.2.log]
  | _ => throw fn
end PyLean.CoreLibs.SymMod
