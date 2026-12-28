import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Dom.Round
import PyLean.TextLibs.Dom.Make
import PyLean.TextLibs.Dom.Reg

/-! `dom.obj` difftest cases, see difftest/textlibs_domobj.py -/

namespace PyLean.TextLibs.Dom.Easy

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

partial def jv : V → Json
  | .none => .null | .bool b => toJson b | .int n => jp [toJson "int", toJson n] | .str t => jp [toJson "str", jt t] | .list l => jp (toJson "list" :: l.map jv) | .tuple l => jp (toJson "tuple" :: l.map jv)
  | .dict => jp [toJson "dict"] | .new c => jp [toJson "new", toJson c] | .obj n => jp [toJson "obj", jn n]
def rv (j : Json) : Except String V := if j == .null then .ok .none else do return .obj (← rn (← ix j 1))
/-- The outcome and the attributes `names` of the object after it -/
def jm (names : List String) (r : M) : Json := jp [match r.1 with | .ok v => jp [toJson "ok", jv v] | .error e => je e, jp (names.map fun n => jv (r.2 n))]
def inits : List (String × (V → V → V → V → O → M)) := [
  ("TypeInfo.__init__", fun a b _ _ => TypeInfo_init a b), ("ProcessingInstruction.__init__", fun a b _ _ => PI_init a b), ("ReadOnlySequentialNamedNodeMap.__init__", fun a _ _ _ => RO_init a),
  ("ElementInfo.__init__", fun a _ _ _ => ElementInfo_init a), ("Identified._identified_mixin_init", fun a b _ _ => Identified_init a b), ("Notation.__init__", fun a b c _ => Notation_init a b c),
  ("Entity.__init__", Entity_init), ("DocumentFragment.__init__", fun _ _ _ _ => Fragment_init), ("CharacterData.__init__", fun _ _ _ _ => CharacterData_init), ("Comment.__init__", fun a _ _ _ => Comment_init a),
  ("NamedNodeMap.__init__", fun a b c _ => Map_init a b c), ("Document.__init__", fun _ _ _ _ => Document_init), ("Element.__init__", fun a b c _ => Element_init a b c), ("Attr.__init__", Attr_init),
  ("NamedNodeMap.__getstate__", fun _ _ _ _ => Map_getstate), ("NamedNodeMap.__setstate__", fun a b c _ => Map_setstate a b c), ("ReadOnlySequentialNamedNodeMap.__getstate__", fun _ _ _ _ => RO_getstate),
  ("ReadOnlySequentialNamedNodeMap.__setstate__", fun a _ _ _ => RO_setstate a), ("ElementInfo.__getstate__", fun _ _ _ _ => ElementInfo_getstate), ("ElementInfo.__setstate__", fun a _ _ _ => ElementInfo_setstate a),
  ("Node.__bool__", fun _ _ _ _ => Node_bool), ("Node._get_localName", fun _ _ _ _ => Node_get_localName), ("Childless._get_firstChild", fun _ _ _ _ => Childless_get_firstChild), ("Childless._get_lastChild", fun _ _ _ _ => Childless_get_lastChild),
  ("Childless.hasChildNodes", fun _ _ _ _ => Childless_hasChildNodes), ("ElementInfo.getAttributeType", fun a _ _ _ => ElementInfo_getAttributeType a), ("ElementInfo.getAttributeTypeNS", fun a b _ _ => ElementInfo_getAttributeTypeNS a b),
  ("ElementInfo.isElementContent", fun _ _ _ _ => ElementInfo_isElementContent), ("ElementInfo.isEmpty", fun _ _ _ _ => ElementInfo_isEmpty), ("ElementInfo.isId", fun a _ _ _ => ElementInfo_isId a), ("ElementInfo.isIdNS", fun a b _ _ => ElementInfo_isIdNS a b),
  ("ReadOnlySequentialNamedNodeMap.removeNamedItem", fun a _ _ _ => RO_removeNamedItem a), ("ReadOnlySequentialNamedNodeMap.removeNamedItemNS", fun a b _ _ => RO_removeNamedItemNS a b),
  ("ReadOnlySequentialNamedNodeMap.setNamedItem", fun a _ _ _ => RO_setNamedItem a), ("ReadOnlySequentialNamedNodeMap.setNamedItemNS", fun a _ _ _ => RO_setNamedItemNS a),
  ("NodeList._set_length", fun a _ _ _ => NodeList_set_length a), ("EmptyNodeList._set_length", fun a _ _ _ => EmptyNodeList_set_length a), ("EmptyNodeList.item", fun a _ _ _ => EmptyNodeList_item a),
  ("EmptyNodeList._get_length", fun _ _ _ _ => EmptyNodeList_get_length), ("Node.__enter__", fun _ _ _ _ => Node_enter 7)]
def lowerA (t : T) : T := t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def ent (j : Json) : Except String Ent := do return (← rt (← ix j 0), ← ro rt (← ix j 1), ← ro rt (← ix j 2))
def infos (j : Json) : Except String Infos := do
  let l ← rl (fun p => do
    let k ← ix p 0
    let key : T ⊕ (T × Option T) ← (match k with | .str _ => do return .inl (← rt k) | _ => do return .inr (← rt (← ix k 0), ← ro rt (← ix k 1)))
    return (key, ← rn (← ix p 1))) j
  return fun k => (l.find? fun p => p.1 = k).map fun p =>
    let n := p.2
    { isId := fun t => (t.length + n) % 2 = 0, isIdNS := fun u t => (u.length + (t.getD []).length + n) % 3 = 0, attrType := fun t => 100 * n + t.length, attrTypeNS := fun u t => 100 * n + 10 * u.length + (t.getD []).length, content := n % 2 = 1 }
/-- The registered implementations of the test: number 1 has every feature, multiples of 3 none, the others those of minidom; the version 9 raises. -/
def implN (k : Nat) : Reg.Impl := ⟨k, fun f v => if v = some (cs "9") then .error ⟨"ZeroDivisionError", []⟩ else .ok (k = 1 || (k % 3 ≠ 0 && hasFeature lowerA f v))⟩
def miniI : Reg.Impl := ⟨0, fun f v => .ok (hasFeature lowerA f v)⟩
def got (j : Json) : Except String (Except E Reg.Got) := do
  match ← (← ix j 0).getStr? with
  | "obj" => return .ok (.obj (← rn (← ix j 1))) | "pair" => return .ok (.pair (← rn (← ix j 1)) (← rn (← ix j 2))) | "none" => return .ok .none
  | _ => return .error (err "ZeroDivisionError" (← (← ix j 1).getStr?))
def jev : Reg.Ev → Json
  | .expat f a => jp [toJson ("expat." ++ f), jn a] | .pull f a kw => jp [toJson ("pull." ++ f), jn a, jp (kw.map fun p => jp [toJson p.1, jo jn p.2])]
  | .getEvent s => jp [toJson "getEvent", jn s] | .expandNode s x => jp [toJson "expandNode", jn s, jn x] | .clear s => jp [toJson "clear", jn s]
def runObj (j : Json) : Except String Json := do
  let op ← (← field j "op").getStr?
  let a ← field j "a"
  let ok (v : Json) : Except String Json := .ok (Json.mkObj [("ok", v)])
  let on := jo jn
  match op with
  | "method" =>
    let name ← (← ix a 0).getStr?
    let names ← rl (fun j => j.getStr?) (← ix a 1)
    let vals ← rl rv (← ix a 2)
    let args ← rl rv (← ix a 3)
    let o : O := fun m => ((names.zip vals).find? fun p => p.1 = m).elim .none (·.2)
    let g (i : Nat) : V := args.getD i .none
    match getters.find? (·.1 = name), setters.find? (·.1 = name), inits.find? (·.1 = name) with
    | some f, _, _ => ok (jm names (f.2.1 o))
    | _, some f, _ => ok (jm names (f.2.1 (g 0) o))
    | _, _, some f => ok (jm names (f.2 (g 0) (g 1) (g 2) (g 3) o))
    | _, _, _ => throw s!"unknown {name}"
  | "list" =>
    let l ← rl rn (← ix a 0)
    let i ← (← ix a 1).getInt?
    ok (jp [toJson (hasChildNodes l), on (firstChild l), on (lastChild l), on (listItem l i), jn (listLength l), jp ((listSetstate l (← ro (rl rn) (← ix a 2))).map jn), jp ((emptyAdd l).map jn)])
  | "feature" =>
    let f ← rt (← ix a 0)
    let v ← ro rt (← ix a 1)
    let d ← (← ix a 2).getBool?
    let r {α : Type} (g : α → Json) (x : Except E α) : Json := match x with | .ok v => jp [toJson "ok", g v] | .error e => je e
    ok (jp [toJson (hasFeature lowerA f v), on (implInterface lowerA 1 f), r toJson (nodeSupported lowerA d f v), r on (nodeInterface lowerA 2 d f)])
  | "split" => let r := nssplit (← rt (← ix a 0)); ok (jp [jo jt r.1, jt r.2])
  | "cmp" =>
    let i ← rn (← ix a 0); let x ← rn (← ix a 1); let i' ← rn (← ix a 2); let y ← ro rn (← ix a 3)
    ok (jp [toJson (mapEq i x i' y), toJson (mapLt i x i' y), toJson (mapGt i x i' y), toJson (mapLe i x i' y), toJson (mapGe i x i' y)])
  | "ro" =>
    let s ← rl ent (← ix a 0); let n ← rt (← ix a 1); let k := (← ro rt (← ix a 2), ← ro rt (← ix a 3)); let i ← (← ix a 4).getInt?
    let r (x : Except E Nat) : Json := match x with | .ok v => jp [toJson "ok", jn v] | .error e => je e
    ok (jp [on (roGet n s 0), on (roGetNS k.1 k.2 s 0), r (roIndex s (.inl n)), r (roIndex s (.inr k)), jn (roLen s), on (roItem s i)])
  | "user" =>
    let mut u : UD := none
    let mut out : List Json := []
    for x in ← ls (← ix a 0) do
      let k ← rt (← ix x 1)
      match ← (← ix x 0).getStr? with
      | "set" => let r := setUserData k (← ro rn (← ix x 2)) (← ro rn (← ix x 3)) u; u := r.2; out := out ++ [on r.1]
      | "get" => out := out ++ [on (getUserData k u)]
      | _ => let bad ← ro rn (← ix x 2)
             let r := callUserData (fun h => some h = bad) u
             out := out ++ [jp [on r.1, jp (r.2.map fun c => jp [jn c.1, jt c.2.1, jn c.2.2])]]
      out := out ++ [jo (fun d => jp (d.map fun e => jp [jt e.1, jn e.2.1, on e.2.2])) u]
    ok (jp out)
  | "info" =>
    let nodes := (← (← ls (← ix a 0)).mapM rnd).toArray
    let h : H := ⟨fun i => nodes[i]?.getD {}, nodes.size⟩
    let i ← infos (← ix a 1)
    ok (jp ((List.range nodes.size).map fun n => match (h.nd n).ty with
      | 2 => jp [toJson (getIsId h i n), on (getSchemaType h i n)]
      | 1 => on ((elemInfo h i n).map fun x => x.attrType [])
      | 3 | 4 => jp [match isWhitespace 60 h i n with | .ok b => toJson b | .error e => je e, on (above 1 h 60 n), on (above 5 h 60 n)]
      | _ => .null))
  | "words" =>
    let ws ← rl rt (← ix a 0)
    let q : T → T := UnicodeObj.unicodeRepr
    let l ← rl (fun p => do return ((← rt (← ix p 0), ← ro rt (← ix p 1)) : T × Option T)) (← ix a 1)
    let hasF : T → Option T → Except E Bool := fun f v => if v = some (cs "9") then .error ⟨"ZeroDivisionError", []⟩ else .ok (hasFeature lowerA f v)
    let im (x : Except E Bool) : Json := match x with | .ok b => jp [toJson "ok", toJson b] | .error e => je e
    ok (jp [match parseFeatures q ws with | .ok l => jp [toJson "ok", jp (l.map fun p => jp [jt p.1, jo jt p.2])] | .error e => je e,
      im (getImpl q lowerA (.text ws)), im (getImpl q lowerA (.pairs l)), im (getImpl q lowerA .none), match goodEnough hasF l with | .ok n => jp [toJson "ok", jn n] | .error e => je e])
  | "getdom" =>
    let regs ← rl (fun p => do
      let k ← rn (← ix p 1)
      return (← rt (← ix p 0), if k = 99 then (.error (err "ValueError" "no") : Except E Reg.Impl) else .ok (implN k))) (← ix a 0)
    let t : Reg.Table := regs.foldl (fun t p => Reg.register p.1 p.2 t) []
    let f ← ix a 3
    let feat : Feat ← (match ← (← ix f 0).getStr? with
      | "text" => do return .text (← rl rt (← ix f 1))
      | _ => do return .pairs (← rl (fun p => do return (← rt (← ix p 0), ← ro rt (← ix p 1))) (← ix f 1)))
    let r := Reg.getDom UnicodeObj.unicodeRepr miniI t (← ro rt (← ix a 1)) 9 (← ro rt (← ix a 2)) feat
    ok (jp [jp (t.map fun p => jt p.1), match r with | .ok d => jp [toJson "ok", jn d.id] | .error e => if e.cls == "model fuel" then toJson "no end" else je e])
  | "defprop" =>
    let mem ← rl rt (← ix a 0); let name ← rt (← ix a 1); let bad ← (← ix a 2).getBool?
    let k : Reg.Cls := fun n => if mem.contains n then some (.fn fun o => if bad then .error ⟨"ZeroDivisionError", []⟩ else .ok (o + n.length)) else none
    let q : T → T := UnicodeObj.unicodeRepr
    let r := Reg.defproperty q (cs "K") k name
    let ju (x : Except E Unit) : Json := match x with | .ok _ => jp [toJson "ok", .null] | .error e => je e
    ok (jp [ju r.1, jo (fun x => match x with | .ok v => jp [toJson "ok", jn v] | .error e => je e) (Reg.readProp r.2 5 name), jo ju (Reg.writeProp q r.2 5 6 name),
      jp ((mem.filter (· ≠ name)).map fun n => toJson (match r.2 n with | some (.fn _) => true | _ => false))])
  | "parse" =>
    let script := (← rl got (← ix a 0)).toArray
    let w : Reg.World := fun log _ => script.getD log.length (.ok .none)
    let x ← rn (← ix a 1); let p ← ro rn (← ix a 2); let b ← ro rn (← ix a 3)
    let r (o : Except E Reg.Got × List Reg.Ev) : Json := jp [match o.1 with | .error e => je e | .ok (.obj n) => jp [toJson "ok", jn n] | .ok _ => jp [toJson "ok", .null], jp (o.2.map jev)]
    ok (jp [r (Reg.parse w x p b), r (Reg.parseString w x p)])
  | "make" =>
    let v ← rl rv (← ix a 0)
    let g (i : Nat) : V := v.getD i .none
    let q ← ro rt (← ix a 1)
    let cls ← (← ix a 2).getStr?
    let own ← ro rn (← ix a 3)
    let f := ["nodeName", "publicId", "systemId", "notationName", "ownerDocument", "childNodes", "nodeValue", "parentNode", "encoding", "version", "actualEncoding"]
    let r (x : Except E Nat) : Json := match x with | .ok v => jp [toJson "ok", jn v] | .error e => je e
    ok (jp [jm f (createEntity (.obj 7) (g 0) (g 1) (g 2) (g 3)), jm f (createNotation (.obj 7) (g 0) (g 1) (g 2)), jm ["name", "nodeName", "entities", "notations", "publicId", "systemId", "parentNode", "ownerDocument"] (DocumentType_init q), r (getCode cls own)])
  | "raises" =>
    let l ← rl rn (← ix a 0)
    let r (x : Except E Json) : Json := match x with | .ok v => jp [toJson "ok", v] | .error e => je e
    ok (jp [r ((domExceptionInit true l).map fun _ => .null), r ((domExceptionInit false l).map fun x => toJson (x == l)), r ((acceptNode 1).map jn)])
  | "typeinfo" => ok (jt (typeInfoRepr UnicodeObj.unicodeRepr (← ro rt (← ix a 0)) (← rt (← ix a 1))))
  | "node" =>
    let nodes := (← (← ls (← ix a 0)).mapM rnd).toArray
    let h : H := ⟨fun i => nodes[i]?.getD {}, nodes.size⟩
    let q ← rt (← ix a 1); let k : Key := (← ro rt (← ix a 2), ← ro rt (← ix a 3))
    ok (jp ((List.range nodes.size).map fun n => match (h.nd n).ty with
      | 1 => let g := (getAttributes n h).1; jp [toJson (n == g.2.2), jp ((g.1.getD []).map fun p => jp [jt p.1, jn p.2]), jn (g.2.1.getD []).length, toJson (mapContains n (.inl q) h), toJson (mapContains n (.inr k) h), on (mapGetD n q (some 77) h), on (getNamedItem n q h), on (getNamedItemNS n k h)]
      | 3 | 4 | 8 => jp [jn (cdLength h n), jt (rep h n), toJson (isSameNode n n), toJson (isSameNode n 0)]
      | _ => .null))
  | _ => throw s!"unknown {op}"
end PyLean.TextLibs.Dom.Easy
