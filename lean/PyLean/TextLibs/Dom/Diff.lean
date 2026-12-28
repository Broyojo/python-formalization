import PyLean.DiffCore
import PyLean.TextLibs.Dom.Write

/-! `dom.*` difftest cases, see difftest/textlibs_dom.py: a heap, and operations one after another; after each the result and the nodes that changed. -/

namespace PyLean.TextLibs.Dom

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def jt (t : T) : Json := toJson (String.ofList (t.map Char.ofNat))
def jo (f : α → Json) : Option α → Json | none => .null | some a => f a
def jn (n : Nat) : Json := toJson n
def jp (l : List Json) : Json := .arr l.toArray
def jnd (x : Nd) : Json := jp [jn x.ty, jt x.name, jt x.data, jo jt x.ns, jo jt x.pre, jo (fun o => jp [jo jt o]) x.loc,
  jo jn x.parent, jo jn x.prev, jo jn x.next, jo jn x.doc, jp (x.kids.map jn),
  jo (fun l => jp (l.map fun p => jp [jt p.1, jn p.2])) x.attrs, jo (fun l => jp (l.map fun p => jp [jo jt p.1.1, jo jt p.1.2, jn p.2])) x.attrsNS,
  toJson x.magic, jo jn x.owner, toJson x.isId, toJson x.spec, jp (x.cache.map fun p => jp [jt p.1, jn p.2]), jo (fun l => jp (l.map jn)) x.stack, toJson x.count, jo jn x.doctype, jo jt x.pub, jo jt x.sys, jo jt x.sub, jo jt x.enc, jo jt x.ver, jo (toJson ·) x.alone, toJson x.noName]
def ls (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def rt (j : Json) : Except String T := do return cs (← j.getStr?)
def ro (f : Json → Except String α) (j : Json) : Except String (Option α) := if j == .null then .ok none else some <$> f j
def rl (f : Json → Except String α) (j : Json) : Except String (List α) := do (← ls j).mapM f
def rn : Json → Except String Nat := Json.getNat?
def ix (j : Json) (i : Nat) : Except String Json := j.getArrVal? i
def rnd (j : Json) : Except String Nd := do
  let loc ← ro (fun j => do ro rt (← ix j 0)) (← ix j 5)
  let attrs ← ro (rl fun p => do return (← rt (← ix p 0), ← rn (← ix p 1))) (← ix j 11)
  let ns ← ro (rl fun p => do return ((← ro rt (← ix p 0), ← ro rt (← ix p 1)), ← rn (← ix p 2))) (← ix j 12)
  let cache ← rl (fun p => do return (← rt (← ix p 0), ← rn (← ix p 1))) (← ix j 17)
  return ⟨← rn (← ix j 0), ← rt (← ix j 1), ← rt (← ix j 2), ← ro rt (← ix j 3), ← ro rt (← ix j 4), loc, ← ro rn (← ix j 6), ← ro rn (← ix j 7), ← ro rn (← ix j 8), ← ro rn (← ix j 9),
    ← rl rn (← ix j 10), attrs, ns, ← (← ix j 13).getInt?, ← ro rn (← ix j 14), ← (← ix j 15).getBool?, ← (← ix j 16).getBool?, cache, ← ro (rl rn) (← ix j 18), ← (← ix j 19).getInt?, ← ro rn (← ix j 20), ← ro rt (← ix j 21), ← ro rt (← ix j 22), ← ro rt (← ix j 23), ← ro rt (← ix j 24), ← ro rt (← ix j 25), ← ro Json.getBool? (← ix j 26), ← (← ix j 27).getBool?, false⟩
def je (e : E) : Json := if e.cls = "model fuel" then jp [toJson "exc", toJson "outOfFuel", jp []] else jp [toJson "exc", toJson e.cls, jp (e.args.map fun | .s t => jt t | .p a b => jp [jo jt a, jo jt b])]
def fuelD : Nat := 60
/-- An operation by its name, with the arguments in JSON -/
def step (op : String) (a : Json) (h : H) : Except String (Except E Json × H) := do
  let n (i : Nat) : Except String Nat := do rn (← ix a i)
  let on (i : Nat) : Except String (Option Nat) := do ro rn (← ix a i)
  let ret {α : Type} (f : α → Json) (r : R α) : Except E Json × H := (r.1.map f, r.2)
  let t (i : Nat) : Except String T := do rt (← ix a i)
  let ot (i : Nat) : Except String (Option T) := do ro rt (← ix a i)
  let int (i : Nat) : Except String Int := do (← ix a i).getInt?
  let key (i : Nat) : Except String Key := do return (← ro rt (← ix a i), ← ro rt (← ix a (i + 1)))
  let ju : Unit → Json := fun _ => .null
  let val (v : Json) : Except E Json × H := (.ok v, h)
  let new (r : Nat × H) : Except E Json × H := (.ok (jn r.1), r.2)
  -- the encodings of the test: ASCII with character references for the rest; an unknown one
  let code : T → Option (T → T) := fun e => if e = cs "us-ascii" then some fun x => x.flatMap fun c => if c < 128 then [c] else cs s!"&#{c};" else none
  match op with
  | "removeChild" => return ret jn (removeChild (← n 1) (← n 2) h)
  | "appendChild" => return ret jn (appendChild fuelD (← n 1) (← n 2) h)
  | "insertBefore" => return ret jn (insertBefore fuelD (← n 1) (← n 2) (← on 3) h)
  | "replaceChild" => return ret (jo jn) (replaceChild fuelD (← n 1) (← n 2) (← n 3) h)
  | "setAttribute" => return ret ju (setAttribute (← n 1) (← t 2) (← t 3) h)
  | "setAttributeNS" => return ret ju (setAttributeNS (← n 1) (← ot 2) (← t 3) (← t 4) h)
  | "getAttribute" => return val (jt (getAttribute (← n 1) (← t 2) h))
  | "getAttributeNS" => return val (jt (getAttributeNS (← n 1) (← key 2) h))
  | "getAttributeNode" => return val (jo jn (getAttributeNode (← n 1) (← t 2) h))
  | "getAttributeNodeNS" => return val (jo jn (getAttributeNodeNS (← n 1) (← key 2) h))
  | "hasAttribute" => return val (toJson (hasAttribute (← n 1) (← t 2) h))
  | "hasAttributeNS" => return val (toJson (hasAttributeNS (← n 1) (← key 2) h))
  | "hasAttributes" => return val (toJson (hasAttributes (← n 1) h))
  | "setAttributeNode" => return ret (jo jn) (setAttributeNode (← n 1) (← n 2) h)
  | "removeAttributeNode" => return ret jn (removeAttributeNode (← n 1) (← on 2) h)
  | "removeAttribute" => return ret ju (removeAttribute (← n 1) (← t 2) h)
  | "removeAttributeNS" => return ret ju (removeAttributeNS (← n 1) (← key 2) h)
  | "setIdAttribute" => return ret ju (setIdAttributeNode fuelD (← n 1) (getAttributeNode (← n 1) (← t 2) h) h)
  | "setIdAttributeNS" => return ret ju (setIdAttributeNode fuelD (← n 1) (getAttributeNodeNS (← n 1) (← key 2) h) h)
  | "setIdAttributeNode" => return ret ju (setIdAttributeNode fuelD (← n 1) (← on 2) h)
  | "attrValue" => return ret ju (setValue (← n 1) (← t 2) h)
  | "attrName" => return (.ok .null, setName (← n 1) (← t 2) h)
  | "attrPrefix" => return ret ju (setPrefix (← n 1) (← ot 2) h)
  | "localName" => return val (jo jt (localName h (← n 1)))
  | "mapAll" =>
    let e ← n 1
    let h := ensure e h
    let i ← (← ix a 2).getInt?
    let k ← t 3
    return (.ok (jp [jn (attrsOf h e).length, jo jn (mapItem e i h), jp ((mapItems e h).map fun p => jp [jt p.1, jt p.2]),
      jp ((mapItemsNS e h).map fun p => jp [jp [jo jt p.1.1, jo jt p.1.2], jt p.2]), jp ((attrsOf h e).map (jt ·.1)),
      jp ((attrsNSOf h e).map fun p => jp [jo jt p.1.1, jo jt p.1.2]), jp ((attrsOf h e).map (jn ·.2)), toJson (dget k (attrsOf h e)).isSome, jo jn (dget k (attrsOf h e))]), h)
  | "mapGet" => let h := ensure (← n 1) h; return ((mapGet (← n 1) (← t 2) h).map jn, h)
  | "mapGetNS" => let h := ensure (← n 1) h; return ((mapGetNS (← n 1) (← key 2) h).map jn, h)
  | "mapSetText" => return ret ju (setItemText (← n 1) (← t 2) (← t 3) (ensure (← n 1) h))
  | "mapSetNode" => return ret ju (setItemNode (← n 1) (← n 2) (ensure (← n 1) h))
  | "setNamedItem" => return ret (jo jn) (setNamedItem (← n 1) (← n 2) (ensure (← n 1) h))
  | "removeNamedItem" => return ret jn (removeNamedItem (← n 1) (← t 2) (ensure (← n 1) h))
  | "removeNamedItemNS" => return ret jn (removeNamedItemNS (← n 1) (← key 2) (ensure (← n 1) h))
  | "mapDel" => return ret ju (mapDel (← n 1) (.inl (← t 2)) (ensure (← n 1) h))
  | "mapDelNS" => return ret ju (mapDel (← n 1) (.inr (← key 2)) (ensure (← n 1) h))
  | "substringData" => return ret jt (substringData (← n 1) (← int 2) (← int 3) h)
  | "appendData" => return ret ju (appendData (← n 1) (← t 2) h)
  | "insertData" => return ret ju (insertData (← n 1) (← int 2) (← t 3) h)
  | "deleteData" => return ret ju (deleteData (← n 1) (← int 2) (← int 3) h)
  | "replaceData" => return ret ju (replaceData (← n 1) (← int 2) (← int 3) (← t 4) h)
  | "splitText" => return ret jn (splitText (← n 1) (← int 2) h)
  | "wholeText" => return ret jt (wholeText fuelD (← n 1) h)
  | "replaceWholeText" => return ret (jo jn) (replaceWholeText fuelD (← n 1) (← t 2) h)
  | "repr" => return val (jt (rep h (← n 1)))
  | "normalize" => return ret ju (normalize fuelD (← n 1) h)
  | "exit" => return ret ju (nodeExit fuelD (← n 1) none none none h)
  | "unlink" => return ret ju (unlink fuelD (← n 1) h)
  | "create" => match ← (← ix a 2).getStr? with
    | "Element" => return new (createElement (← n 1) (← t 3) h)
    | "ElementNS" => return new (createElementNS (← n 1) (← ot 4) (← t 3) h)
    | "Text" => return new (createTextNode (← n 1) (← t 3) h)
    | "CDATA" => return new (createCDATASection (← n 1) (← t 3) h)
    | "Comment" => return new (createComment (← n 1) (← t 3) h)
    | "PI" => return new (createProcessingInstruction (← n 1) (← t 3) (← t 4) h)
    | "Fragment" => return new (createDocumentFragment (← n 1) h)
    | "Attr" => return ret jn (createAttribute (← n 1) (← t 3) h)
    | "AttrNS" => return ret jn (createAttributeNS (← n 1) (← ot 4) (← t 3) h)
    | _ => throw "create"
  | "cloneNode" => return ret (jo jn) (cloneNode fuelD (← n 1) (← (← ix a 2).getBool?) h)
  | "importNode" => return ret jn (importNode fuelD (← n 1) (← n 2) (← (← ix a 3).getBool?) h)
  | "byTag" => return val (jo (fun l => jp (l.map jn)) (byTag h (← t 2) fuelD (← n 1) []))
  | "byNS" => return val (jo (fun l => jp (l.map jn)) (byNS h (← ot 2) (← t 3) fuelD (← n 1) []))
  | "renameNode" => return ret jn (renameNode fuelD (← n 1) (← n 2) (← ot 3) (← t 4) h)
  | "getElementById" => return ret (jo jn) (getElementById 400 (← n 1) (← t 2) h)
  | "createDocument" => return ret jn (createDocument (← ot 1) (← ot 2) (← on 3) h)
  | "createDocumentType" => return new (createDocumentType (← t 1) (← ot 2) (← ot 3) h)
  | "writexml" =>
    let (r, w) := writexml fuelD (← n 1) (← t 2) (← t 3) (← t 4) ([], h)
    return (match r with | .ok () => .ok (jp [jt w.1, .null]) | .error e => .ok (jp [jt w.1, je e]), w.2)
  | "toprettyxml" => return ret jt (toprettyxml code fuelD (← n 1) (← t 2) (← t 3) (← ot 4) (← ro Json.getBool? (← ix a 5)) h)
  | "toxml" => return ret jt (toxml code fuelD (← n 1) (← ot 2) (← ro Json.getBool? (← ix a 3)) h)
  | _ => throw s!"unknown operation {op}"
def runDom (j : Json) : Except String Json := do
  let mut nodes := (← (← ls (← field j "heap")).mapM rnd).toArray
  let mut out : Array Json := #[]
  for a in ← ls (← field j "ops") do
    let cur := nodes
    let h : H := ⟨fun i => cur[i]?.getD {}, cur.size⟩
    let (r, h') ← step (← (← ix a 0).getStr?) a h
    nodes := (List.range h'.top).toArray.map h'.nd
    let ch := (List.range h'.top).filter fun i => cur[i]? ≠ some (h'.nd i)
    out := out.push (jp [match r with | .ok v => jp [toJson "ok", v] | .error e => je e, jp (ch.map fun i => jp [jn i, jnd (h'.nd i)])])
  return Json.mkObj [("ok", .arr out)]
def run (fn : String) (j : Json) : Except String Json :=
  if fn.startsWith "dom.seq" then runDom j else throw s!"unknown {fn}"
end PyLean.TextLibs.Dom
