import PyLean.DiffCore
import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Dom.Expat
import PyLean.TextLibs.Dom.ExpatInfo

/-! `xb.*` difftest cases, see difftest/textlibs_expatbuilder.py -/

namespace PyLean.TextLibs.Dom.Xb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

def rb (j : Json) : Except String Bool := j.getBool?
def rev (j : Json) : Except String Ev := do
  let t (i : Nat) := do rt (← ix j i)
  let ot (i : Nat) := do ro rt (← ix j i)
  match ← (← ix j 0).getStr? with
  | "xml" => return .xmlDecl (← ot 1) (← ot 2) (← (← ix j 3).getInt?)
  | "dt" => return .startDt (← t 1) (← ot 2) (← ot 3) (← rb (← ix j 4))
  | "enddt" => return .endDt
  | "ent" => return .entity (← t 1) (← rb (← ix j 2)) (← ot 3) (← ot 4) (← ot 5) (← ot 6)
  | "nota" => return .notation (← t 1) (← ot 2) (← ot 3)
  | "el" => return .elDecl (← t 1) (← rn (← ix j 2))
  | "att" => return .attDecl (← t 1) (← t 2) (← t 3) (← ot 4) (← rb (← ix j 5))
  | "ns" => return .nsDecl (← ot 1) (← ot 2)
  | "bad" => return .bad ⟨"ExpatError", [.s (← t 1)]⟩
  | "start" => return .start (← t 1) (← rl (fun p => do return (← rt (← ix p 0), ← rt (← ix p 1))) (← ix j 2))
  | "stop" => return .stop (← t 1)
  | "text" => return .text (← t 1)
  | "cdon" => return .cdOn
  | "cdoff" => return .cdOff
  | "com" => return .com (← t 1)
  | "pi" => return .pi (← t 1) (← t 2)
  | x => throw x
def rxev (j : Json) : Except String XEv := do match ← (← ix j 0).getStr? with
  | "dt" => return .startDt (← rb (← ix j 1))
  | "dflt" => return .default (← rt (← ix j 1))
  | "enddt" => return .endDt
  | "start" => return .start
  | "bad" => return .bad ⟨"ExpatError", [.s (← rt (← ix j 1))]⟩
  | x => throw x
/-- An int; a long one comes as a sign and digits to the base 16. -/
def rint (j : Json) : Except String Int := match j with
  | .str s => pure (let n : Nat := (s.toList.drop 1).foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0; if s.startsWith "-" then -(n : Int) else n)
  | _ => j.getInt?
/-- What the filter does: a table by nodeName; 9 raises KeyError. -/
def acts (l : List (T × Int)) (h : H) (n : Nat) : Act := match l.find? fun p => p.1 == (h.nd n).name with
  | some (_, 9) => .exc (err "KeyError" "boom")
  | some (_, v) => .ret v
  | none => .ret 1
def rflt (j : Json) : Except String Flt := do
  let tab (i : Nat) : Except String (List (T × Int)) := do rl (fun p => do return (← rt (← ix p 0), ← rint (← ix p 1))) (← ix j i)
  return ⟨← rn (← ix j 0), acts (← tab 1), acts (← tab 2)⟩
def ropt (j : Json) : Except String Opt := do
  return ⟨← rb (← ix j 0), ← rb (← ix j 1), ← rb (← ix j 2), ← rb (← ix j 3), ← rb (← ix j 4), ← rb (← ix j 5), ← ro rflt (← ix j 6)⟩
def pos (l : List Nat) (o : Option Nat) : Json := match o with | none => .null | some n => match l.idxOf? n with | some i => jn i | none => toJson "elsewhere"
/-- The node with all that is below it; a sibling is given by its place in the list. -/
def dump (h : H) (doc : Nat) (sibs : List Nat) (up : Option Nat) : Nat → Nat → Json
  | 0, _ => .null
  | k + 1, n =>
    let x := h.nd n
    let ats := (attrsOf h n).map fun p =>
      let a := h.nd p.2
      jp [jt p.1, jt a.name, if a.nul = true then .null else jt a.data, jo jt a.ns, jo jt a.pre, jo jt (localName h p.2), toJson (decide (a.owner = some n ∧ a.doc = some doc)), jp (a.kids.map fun t => if (h.nd t).nul = true then .null else jt (h.nd t).data)]
    let ns := (attrsNSOf h n).map fun p => jp [jo jt p.1.1, jo jt p.1.2, jt (h.nd p.2).name]
    jp [jn x.ty, jt x.name, jt x.data, jo jt x.ns, jo jt x.pre, jo jt (localName h n), jo jt x.pub, jo jt x.sys, jo jt x.sub, jp ats, jp ns,
      toJson (decide (x.doc = some doc) || n == doc), toJson (decide (x.parent = up)), pos sibs x.prev, pos sibs x.next, jp (x.kids.map fun c => dump h doc x.kids (some n) k c)]
def jdecl (d : Decl) : Json := jp [jt d.name, jo jt d.pub, jo jt d.sys, jo jt d.nota, jo jt d.value]
/-- A document that the caller has, or the unfinished one of a builder -/
def jgot (h : H) (r : Got) : Json :=
  let d := h.nd r.doc
  let dt := match d.doctype with | some n => jp [toJson (d.kids.contains n), jp (r.ents.map jdecl), jp (r.nots.map jdecl)] | none => .null
  let infos := jp (r.info.map fun p => jp [jt p.1, jo jn p.2.model, jp (p.2.attrs.map fun a => jp [jt a.1, jt a.2.1, jo jt a.2.2.1, toJson a.2.2.2])])
  jp [dump h r.doc [] none 60 r.doc, dt, infos, jo jt d.ver, jo jt d.enc, jo toJson d.alone]
/-- What the builder is between two parses -/
def jb (s : B) : Json := jp [toJson s.live, jgot s.h (got s), toJson (s.cur == some s.doc), toJson s.cd, jp (s.nsq.map fun p => jp [jo jt p.1, jo jt p.2]), toJson s.finE]
/-- One builder for all texts, up to one that ends with an exception; at the end, all documents once more -/
def runDocs (o : Opt) : List (List Ev × List XEv) → List Got → B → List Json
  | [], l, s => [jp (l.map (jgot s.h))]
  | (evs, xs) :: r, l, s => match parseString o evs xs s with
    | (.ok g, t) => jp [toJson "ok", jgot t.h g, jb t] :: runDocs o r (l ++ [g]) t
    | (.error e, t) => [jp [je e, .null, jb t], jp (l.map (jgot t.h))]
def runP (j : Json) : Except String Json := do
  let o ← ropt (← field j "opts")
  let docs ← rl (fun p => do return ((← rl rev (← ix p 0)), (← rl rxev (← ix p 1)))) (← field j "docs")
  let s := new o ⟨fun _ => {}, 0⟩
  let s := match j.getObjVal? "reset" with | .ok (.bool true) => reset o s | _ => s
  return Json.mkObj [("ok", jp (jb s :: runDocs o docs [] s))]
def jx (f : α → Json) : Except E α → Json | .ok a => f a | .error e => je e
def rdecl (j : Json) : Except String Decl := do
  let ot (i : Nat) := do ro rt (← ix j i)
  return { name := ← rt (← ix j 0), pub := ← ot 1, sys := ← ot 2, nota := ← ot 3, value := ← ot 4 }
def runI (j : Json) : Except String Json := do
  let ats ← rl (fun p => do return ((← rt (← ix p 0)), (← rt (← ix p 1)), (← ro rt (← ix p 2)), (← rb (← ix p 3)))) (← field j "attrs")
  let i0 := EI.init (← rt (← field j "tag")) (← ro rn (← field j "model"))
  let i := EI.setstate (EI.init (cs "other") none) (EI.getstate { i0 with info := { i0.info with attrs := ats } })
  let a ← rt (← field j "name"); let u ← ro rt (← field j "uri")
  let jb (b : Bool) := toJson b
  return Json.mkObj [("ok", jp [jt i.tag, jo jn i.info.model, jn i.info.attrs.length, jx (jo jt) (i.getAttributeType a), jo jt (i.getAttributeTypeNS u a), jb i.isElementContent, jb i.isEmpty, jb (i.isId (.name a)), jb (i.isIdNS u a u a)])]
def runN (j : Json) : Except String Json := do
  return Json.mkObj [("ok", jx (fun (u, l, p, q) => jp [jt u, jt l, jo jt p, jt q]) (nsName (← rt (← field j "name"))))]
def runD (j : Json) : Except String Json := do
  let c ← match ← (← field j "ctx").getStr? with
    | "document" => pure Ctx.document
    | "none" => pure (Ctx.node none)
    | _ => pure (Ctx.node (some (← rl rdecl (← field j "ents"), ← rl rdecl (← field j "nots"))))
  return Json.mkObj [("ok", jx jt (getDeclarations c))]
def run' (fn : String) (j : Json) : Except String Json := match fn with
  | "xb.parse" => runP j
  | "xb.info" => runI j
  | "xb.nsname" => runN j
  | "xb.decls" => runD j
  | _ => throw s!"unknown {fn}"
end PyLean.TextLibs.Dom.Xb
