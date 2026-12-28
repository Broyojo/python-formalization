import PyLean.DiffCore
import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Dom.ExpatMake
import PyLean.TextLibs.Dom.ExpatSkip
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
def rrd (j : Json) : Except String Rd := do match ← (← ix j 0).getStr? with
  | "buf" => return .buf (← rl rev (← ix j 1))
  | _ => return .exc ⟨"OSError", [.s (← rt (← ix j 1))]⟩
def jeff (l : List Eff) : Json := jp (l.map fun | .opened n m => jp [jt n, jt m] | .closed => toJson "close")
/-- parseFile of a builder, or parse of the module with a file or a name -/
def runF (j : Json) : Except String Json := do
  let l ← rl rrd (← field j "reads")
  let xs ← rl rxev (← field j "xs"); let fin ← rl rev (← field j "fin")
  let h : H := ⟨fun _ => {}, 0⟩
  let file (n : Nat) : List Rd := if n = 16384 then l else [.exc (err "Other" s!"read({n})")]
  let out (r : Except E Got) (h : H) : List Json := match r with | .ok g => [toJson "ok", jgot h g] | .error e => [je e, .null]
  match ← (← field j "how").getStr? with
  | "builder" =>
    let o ← ropt (← field j "opts")
    let (r, s) := parseFileR o file xs fin (new o h)
    return Json.mkObj [("ok", jp (out r s.h ++ [jb s]))]
  | how =>
    let name ← rt (← field j "name")
    let src : Src := if how = "file" then .file file else if how = "path" then .path name (.ok file) else .path name (.error ⟨"OSError", [.s (cs "no")]⟩)
    let (r, h, ef) := parseM (← ro rb (← field j "ns")) src xs fin h
    return Json.mkObj [("ok", jp (out r h ++ [jeff ef]))]
/-- The parse of a fragment. The heap: 0 the original document, 1 its DocumentType, from 2 on the context and its ancestors below the document. -/
def rfev (j : Json) : Except String FEv := do match ← (← ix j 0).getStr? with
  | "ref" =>
    let l ← rl rev (← ix j 5); let x ← ro rt (← ix j 1)
    return .ref x (← ro rt (← ix j 2)) (← ro rt (← ix j 3)) (← ro rt (← ix j 4)) fun y _ => if y = x then l else [.bad (err "Other" "context")]
  | _ => return .ev (← rev j)
def runG (j : Json) : Except String Json := do
  let given ← ro ropt (← field j "opts"); let cls ← ro rb (← field j "cls")
  let dt ← ro (fun p => do return ((← ro rt (← ix p 0)), (← ro rt (← ix p 1)), (← ro rt (← ix p 2)), (← rl rdecl (← ix p 3)), (← rl rdecl (← ix p 4)))) (← field j "doctype")
  let chain ← rl (ro (rl fun p => do return ((← ro rt (← ix p 0)), (← ro rt (← ix p 1))))) (← field j "chain")
  let inDoc ← rb (← field j "inDoc"); let owned ← rb (← field j "owned")
  let n := chain.length
  let dc ← field j "doc"; let ver ← ro rt (← ix dc 0); let enc ← ro rt (← ix dc 1)
  let h : H := ⟨fun x => if x = 0 then { ty := 9, name := cs "#document", doctype := dt.map fun _ => 1, ver := ver, enc := enc }
    else if x = 1 then match dt with | some (p, s, b, _) => { ty := 10, doc := some 0, pub := p, sys := s, sub := b } | none => {}
    else if x < n + 2 then { ty := 1, doc := if owned = true then some 0 else none, parent := if x + 1 < n + 2 then some (x + 1) else if inDoc = true then some 0 else none } else {}, n + 2⟩
  let w : Side := ⟨fun _ => match dt with | some (_, _, _, e, m) => (e, m) | none => ([], []), fun x => if x = 0 then none else (chain[x - 2]?).getD none⟩
  let c := if n = 0 then 0 else 2
  let runs ← rl (fun q => do return ((← rt (← field q "text")), (← rl rfev (← field q "calls")), (← rt (← field q "done")), (← ro rt (← field q "source")))) (← field j "runs")
  let calls (q : T × List FEv × T × Option T) (done : Bool) (t : T) : List FEv :=
    if done = true then [.ev (.bad ⟨"ExpatError", [.s q.2.2.1]⟩)] else if t = q.1 then q.2.1 else [.ev (.bad (err "Other" (String.ofList (t.map Char.ofNat))))]
  let boom : E := ⟨"OSError", [.s (cs "boom")]⟩
  let file (r : Except E T) (n : Option Nat) : Except E T := if n = none then r else .error (err "Other" "read(n)")
  let frag (h : H) (r : Except E (Option Nat)) : List Json := match r with
    | .error e => [je e, .null]
    | .ok none => [toJson "ok", .null]
    | .ok (some f) => let x := h.nd f; [toJson "ok", jp [jn x.ty, toJson (x.doc == some 0), toJson x.parent.isNone, jp (x.kids.map fun c => dump h 0 x.kids (some f) 60 c)]]
  let docs (h : H) : Json := jp [jo jt (h.nd 0).ver, jo jt (h.nd 0).enc]
  match ← (← field j "how").getStr?, runs with
  | "builder", _ =>
    let m := initF (nsArg cls) c given h
    let o := m.opt; let x := m.m.opts
    let made := jp [toJson m.m.cls, jp [toJson x.ns, toJson x.nsDecls, toJson x.entities, toJson x.white, toJson x.cdata, toJson x.comments, toJson x.flt.isSome], toJson m.m.ctl.isSome, toJson m.m.plain, jn m.ctx, jo jn m.orig, jo jn m.frag]
    let step (st : List Json × FB) (q : T × List FEv × T × Option T) : List Json × FB :=
      let (r, f) := match q.2.2.2 with | some t => (if q.2.2.1 = cs "file" then parseFileF o w (calls q) (n + 2) (file (.ok t)) st.2 else parseStringF o w (calls q) (n + 2) t st.2) | none => parseFileF o w (calls q) (n + 2) (file (.error boom)) st.2
      (st.1 ++ [jp (frag f.b.h r ++ [toJson f.frag.isNone, jo jt f.source, docs f.b.h, jb f.b])], f)
    return Json.mkObj [("ok", jp (runs.foldl step ([made], m.fb)).1)]
  | how, q :: _ =>
    let name ← rt (← field j "name")
    let rd : Except E T := match q.2.2.2 with | some t => .ok t | none => .error boom
    let (r, h, ef) := if how = "string" then let (r, h) := parseFragmentString cls w (calls q) (n + 2) (q.2.2.2.getD []) c h; (r, h, []) else
      parseFragment cls w (calls q) (n + 2) (if how = "file" then .file (file rd) else if how = "path" then .path name (.ok (file rd)) else .path name (.error ⟨"OSError", [.s (cs "no")]⟩)) c h
    return Json.mkObj [("ok", jp (frag h r ++ [docs h, jeff ef]))]
  | _, _ => throw "no runs"
/-- InternalSubsetExtractor.parseFile, and getSubset -/
def runEx (j : Json) : Except String Json := do
  let l ← rl (fun q => do match ← (← ix q 0).getStr? with
    | "buf" => return XRd.buf (← rl rxev (← ix q 1))
    | _ => return XRd.exc ⟨"OSError", [.s (← rt (← ix q 1))]⟩) (← field j "reads")
  let (r, x) := extractFile l (← rl rxev (← field j "fin")) (match ← ro rt (← field j "before") with | some t => .text t | none => .none)
  return Json.mkObj [("ok", jp [match r with | .ok () => toJson "ok" | .error e => je e, match x with | .none => .null | .text t => jt t | .parts l => jp (l.map jt)])]
def jpsr (p : Psr) : Json := jp [toJson p.prefixes, toJson p.buffer, toJson p.ordered, toJson p.specified, jp ((p.handlers.toArray.qsort fun a b => a.1 < b.1).toList.map fun x => jp [toJson x.1, toJson x.2])]
/-- A constructor, or makeBuilder, and then getParser twice -/
def runM (j : Json) : Except String Json := do
  let o ← ro ropt (← field j "opts")
  let h : H := ⟨fun _ => {}, 0⟩
  let m := match ← (← field j "how").getStr? with
    | "make" => makeBuilder (o.getD {}) h
    | "ns" => initM true o h
    | _ => initM false o h
  let x := m.opts
  let (p, b) := getParserP { x with ns := m.cls } {}
  let (q, c) := getParserP { x with ns := m.cls } b
  return Json.mkObj [("ok", jp [toJson m.cls, jp [toJson x.ns, toJson x.nsDecls, toJson x.entities, toJson x.white, toJson x.cdata, toJson x.comments, toJson x.flt.isSome], toJson m.ctl.isSome, toJson m.plain, jb m.st, jpsr p, toJson (q == p && c == b), toJson (b.intern == some p.id)])]
def runS (j : Json) : Except String Json := do
  let l ← rl (fun p => do return ((← rt (← ix p 0)), (← rn (← ix p 1)))) (← field j "texts")
  let r := l.foldl (fun (r : List Nat × List (T × Nat)) x => let (i, t) := intern x.1 x.2 r.2; (r.1 ++ [i], t)) ([], [])
  return Json.mkObj [("ok", jp [jp (r.1.map jn), jp (r.2.map fun x => jp [jt x.1, jn x.2])])]
def run' (fn : String) (j : Json) : Except String Json := match fn with
  | "xb.parse" => runP j
  | "xb.info" => runI j
  | "xb.file" => runF j
  | "xb.make" => runM j
  | "xb.extract" => runEx j
  | "xb.frag" => runG j
  | "xb.intern" => runS j
  | "xb.nsname" => runN j
  | "xb.decls" => runD j
  | _ => throw s!"unknown {fn}"
end PyLean.TextLibs.Dom.Xb
