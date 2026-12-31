import PyLean.CoreLibs.Dsc.Descr
import PyLean.CoreLibs.Dsc.PropTwin
import PyLean.CoreLibs.Dsc.Proxy
import PyLean.CoreLibs.Blt.EnvDiff

/-! Difftest of Dsc, difftest/corelibs_descr.py. The outside has small maps, properties, descriptors and classes, and stand-ins whose methods are written to a log and give what is next on a tape. -/

namespace PyLean.CoreLibs.Dsc.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt
open PyLean.CoreLibs.Blt.EnvDiff (D X arr te err list isAttr encX)

def rs := EnvDiff.reprStr

/-- ssub is a subclass of str with a `__str__` of its own; x a stand-in; odd an object, or a class, that is told by a name; map a map of the case, or a new one with the number 0; view what a method of a map gives; px a mappingproxy; p a property; cls a class of the case and obj its instance; d a descriptor, w a method-wrapper, cm a bound C function -/
inductive V | none | ni | b (v : Bool) | i (v : Int) | s (v : String) | ssub (v : String) | x (n : Nat) | odd (t : String) | map (id : Nat) (kind : String) (l : List (String × Int)) | view (kind : String) (l : List String)
  | px (v : V) | p (n : Nat) | cls (n : Nat) | obj (n : Nat) | d (n : Nat) | w (d : Nat) (self : V) | cm (d : Nat) (self c : V)
  deriving DecidableEq, Inhabited
/-- An answer of the outside; `act` comes with something that is done before -/
inductive T | val (v : V) | raise (kind : String) (n : Nat) | act (name : String) (v : V)
structure Rec where
  body : Body
  type : V
  name : Option V
  qual : Option V := none
structure St where
  tape : List T
  log : Array Json := #[]
  props : List (Nat × String × Fields V × Option V) := []
  descrs : List Rec := []
  slots : List (Nat × V) := []
  deep : Bool := false
structure Case where
  attrs : List (Nat × List (String × T)) := []
  names : List String := []

def pairsE (l : List (String × Int)) : Json := arr (l.map fun p => arr [p.1, toString p.2])
def enc : V → Json
  | .none => arr ["n"] | .ni => arr ["ni"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .s v => arr ["s", v] | .ssub v => arr ["ssub", v] | .x n => arr ["x", n] | .odd t => arr ["odd", t]
  | .map 0 k l => arr ["new", k, pairsE l] | .map n _ _ => arr ["m", n] | .view k l => arr ["view", k, arr (l.map fun (t : String) => (t : Json))] | .px v => arr ["px", enc v]
  | .p n => arr ["p", n] | .cls n => arr ["cls", n] | .obj n => arr ["obj", n] | .d n => arr ["d", n] | .w d v => arr ["w", d, enc v] | .cm d v c => arr ["cm", d, enc v, match c with | .ni => arr ["null"] | c => enc c]
def optE : Option V → Json | none => arr ["null"] | some v => enc v
def listE (l : List V) : Json := arr (l.map enc)
def raised (k : String) (n : Nat) : X := .tape k n
def write (f : String) (args : List Json) (s : St) : St := { s with log := s.log.push (arr [f, arr args]) }
def next (s : St) : T × St := match s.tape with | [] => (.val .none, s) | t :: r => (t, { s with tape := r })
def map' (f : α → β) (r : Except X α × St) : Except X β × St := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)
def done (r : Option (Res X St α)) (s0 : St) : Except X α × St := match r with | none => (te "STEPS", s0) | some (.ok v, s) => (.ok v, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new k t), s) => (err k t, s)
def plain (t : T) : Except X V := match t with | .val v => .ok v | .raise k n => .error (.tape k n) | .act _ v => .ok v
def pop (f : String) (args : List Json) (s : St) : Except X V × St := let (t, s) := next (write f args s); (plain t, s)

/-! ### mappingproxy -/
def tname : V → String
  | .none => "NoneType" | .ni => "NotImplementedType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "Stand" | .odd t => t | .map _ "OrderedDict" _ => "collections.OrderedDict" | .map _ k _ => k | .px _ => "mappingproxy" | _ => "?"
def isMap : V → Bool | .map _ _ _ => true | _ => false
def merge (a b : List (String × Int)) : List (String × Int) := b.foldl (fun l p => if (l.lookup p.1).isSome then l.map fun q => if q.1 = p.1 then p else q else l ++ [p]) a
def sameItems (a b : List (String × Int)) : Bool := a.length == b.length && a.all fun (p : String × Int) => b.lookup p.1 == some p.2
def reprMap (k : String) (l : List (String × Int)) : String :=
  let b := "{" ++ ", ".intercalate (l.map fun p => s!"{rs p.1}: {p.2}") ++ "}"
  if k = "frozendict" ∨ k = "OrderedDict" then (if l = [] then k ++ "()" else s!"{k}({b})") else b
def lookup (kind : String) (l : List (String × Int)) (key : V) : Except X (Option Int) := match key with
  | .s t => .ok (l.lookup t)
  | .odd "list" => let k := if kind = "frozendict" then kind else "dict"; te s!"cannot use 'list' as a {k} key (unhashable type: 'list')"
  | _ => .ok none
def asInt : V → Int | .i v => v | _ => 7
def asStr : V → String | .s v => v | _ => "?"
def truth : V → Bool | .none => false | .b v => v | .i v => v ≠ 0 | .s v => v ≠ "" | _ => true
def viewOf (k name : String) (l : List (String × Int)) : V :=
  let o := k = "OrderedDict"
  let keys := l.map (·.1)
  match name with
  | "keys" => .view (if o then "odict_keys" else "dict_keys") keys
  | "values" => .view (if o then "odict_values" else "dict_values") (l.map fun p => toString p.2)
  | "items" => .view (if o then "odict_items" else "dict_items") (l.map fun p => s!"{p.1}={p.2}")
  | "iter" => .view (if o then "odict_iterator" else "dict_keyiterator") keys
  | _ => .view (if o then "odict_iterator" else "dict_reversekeyiterator") keys.reverse
def cmpName : Cmp → String | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
def noOr (a b : V) (s : St) : Except X V × St := (te s!"unsupported operand type(s) for |: '{tname a}' and '{tname b}'", s)

def px : Nat → PxEnv V X St
  | 0 => { none := .none, notImpl := .ni, mapping := id, tname := fun v _ => tname v, isProxy := fun _ => false, exactDict := fun _ => false, exactAnyDict := fun _ => false, exactODict := fun _ => false, isMapping := fun _ => false, isList := fun _ => false, isTuple := fun _ => false, size := fun _ s => (te "DEPTH", s), getItem := fun _ _ s => (te "DEPTH", s), numberOr := fun _ _ s => (te "DEPTH", s), dictContains := fun _ _ s => (te "DEPTH", s), seqContains := fun _ _ s => (te "DEPTH", s), method := fun _ _ _ s => (te "DEPTH", s), iter := fun _ s => (te "DEPTH", s), hash := fun _ s => (te "DEPTH", s), str := fun _ s => (te "DEPTH", s), repr := fun _ s => (te "DEPTH", s), richCompare := fun _ _ _ s => (te "DEPTH", s), dictCopy := fun _ s => (te "DEPTH", s), newProxy := fun m s => (.px m, s) }
  | n + 1 =>
    let N := px n
    let r {α : Type} (p : L X St α) (s : St) : Except X α × St := done (p.run 50 s) s
    let contains (m key : V) (s : St) : Except X Bool × St := match m with
      | .map _ k l => ((lookup k l key).map (·.isSome), s)
      | .s t => (match key with | .s u => (.ok (u.isEmpty || (t.splitOn u).length > 1), s) | v => (te s!"'in <string>' requires string as left operand, not {tname v}", s))
      | .px _ => r (pxContains_ N m key) s
      | m => map' truth (pop "contains" [enc m, enc key] s)
    -- the slot of the type of a for a comparison with b, which can give NotImplemented
    let slot (a b : V) (c : Cmp) (s : St) : Except X V × St := match a, b with
      | .x _, _ => pop (cmpName c) [enc a, enc b] s
      | .map _ "E" _, _ => pop (cmpName c) [enc a, enc b] s
      | .px _, _ => r (pxCompare_ N a b c) s
      | .map _ k l, .map _ k' l' => (.ok (.b ((if k = "OrderedDict" ∧ k' = "OrderedDict" then l == l' else sameItems l l') == (c == .eq))), s)
      | .s t, .s u => (.ok (.b ((t == u) == (c == .eq))), s)
      | _, _ => (.ok .ni, s)
    let compare (a b : V) (c : Cmp) (s : St) : Except X V × St :=
      let first := match a, b with | .map _ "dict" _, .map _ k _ => k != "dict" && k != "frozendict" | _, _ => false
      let tries := if first then [(b, a), (a, b)] else [(a, b), (b, a)]
      let rec go : List (V × V) → St → Except X V × St
        | [], s => (.ok (.b ((a == b) == (c == .eq))), s)
        | (u, v) :: l, s => match slot u v c s with | (.ok .ni, s) => go l s | r => r
      go tries s
    let orSlot (a b : V) (s : St) : Except X V × St := match a, b with
      | .map _ k l, .map j k' l' =>
        if k = "dict" ∧ k' = "OrderedDict" ∨ k = "OrderedDict" then (.ok (.map 0 "OrderedDict" (merge l l')), s) else
        if k = "frozendict" then (if l = [] ∧ k' = "frozendict" then (.ok b, s) else if l' = [] ∧ (k' = "dict" ∨ k' = "frozendict") then (.ok a, s) else (.ok (.map 0 k (merge l l')), s))
        else let _ := j; (.ok (.map 0 "dict" (merge l l')), s)
      | _, _ => (.ok .ni, s)
    let or (a b : V) (s : St) : Except X V × St :=
      let left := match a with | .x _ => pop "or" [enc a, enc b] s | .px _ => r (pxOr_ N a b) s | _ => orSlot a b s
      match left with
      | (.ok .ni, s) => (match a, b with
        | .px _, .px _ => noOr a b s
        | .x _, .x _ => noOr a b s  -- the right one of one class is not asked
        | _, .x _ => (match pop "ror" [enc b, enc a] s with | (.ok .ni, s) => noOr a b s | r => r)
        | _, .px _ => r (pxOr_ N a b) s
        | _, _ => noOr a b s)
      | r => r
    let method (m : V) (name : String) (args : List V) (s : St) : Except X V × St := match m with
      | .map _ k l => (match name with
        | "get" => ((lookup k l (args.headD .none)).map fun o => match o with | some v => .i v | none => args.getD 1 .none, s)
        | "copy" => (.ok (if k = "frozendict" then m else .map 0 (if k = "OrderedDict" then k else "dict") l), s)
        | _ => (.ok (viewOf k name l), s))
      | .px _ => (match name with | "get" => r (pxGet_ N m args) s | "copy" => r (pxCopy_ N m) s | "keys" => r (pxKeys_ N m) s | "values" => r (pxValues_ N m) s | "items" => r (pxItems_ N m) s | _ => r (pxReversed_ N m) s)
      | .x _ => pop name (enc m :: args.map enc) s
      | m => (err "AttributeError" s!"'{tname m}' object has no attribute '{name}'", s)
    let repr (m : V) (s : St) : Except X String × St := match m with
      | .map _ k l => (.ok (reprMap k l), s) | .s t => (.ok (rs t), s) | .px _ => r (pxRepr_ N m) s | m => map' asStr (pop "repr" [enc m] s)
    { none := .none, notImpl := .ni, tname := fun v _ => tname v
      mapping := fun v => match v with | .px m => m | v => v
      isProxy := fun v => match v with | .px _ => true | _ => false
      exactDict := fun v => match v with | .map _ "dict" _ => true | _ => false
      exactAnyDict := fun v => match v with | .map _ "dict" _ => true | .map _ "frozendict" _ => true | _ => false
      exactODict := fun v => match v with | .map _ "OrderedDict" _ => true | _ => false
      isMapping := fun v => match v with | .map _ _ _ => true | .px _ => true | .x _ => true | .s _ => true | .odd "list" => true | .odd "tuple" => true | .odd "ListSub" => true | .odd "TupleSub" => true | .odd "bytes" => true | _ => false
      isList := fun v => v == .odd "list" || v == .odd "ListSub"
      isTuple := fun v => v == .odd "tuple" || v == .odd "TupleSub"
      size := fun m s => match m with | .map _ _ l => (.ok l.length, s) | .s t => (.ok t.length, s) | .px _ => r (pxLen_ N m) s | m => map' asInt (pop "len" [enc m] s)
      getItem := fun m key s => match m with
        | .map _ k l => (match lookup k l key with | .error e => (.error e, s) | .ok (some v) => (.ok (.i v), s) | .ok none => (err "KeyError" (match key with | .s t => rs t | .i v => toString v | .none => "None" | _ => "?"), s))
        | .s t => (match key with | .i v => (match (let v := if v < 0 then v + t.length else v; if v < 0 then none else t.toList[v.toNat]?) with | some c => (.ok (.s (String.singleton c)), s) | none => (err "IndexError" "string index out of range", s)) | k => (te s!"string indices must be integers, not '{tname k}'", s))
        | .px _ => r (pxGetitem_ N m key) s
        | m => pop "getitem" [enc m, enc key] s
      numberOr := or, dictContains := contains, seqContains := contains, method := method
      iter := fun m s => match m with | .map _ k l => (.ok (viewOf k "iter" l), s) | .s t => (.ok (.view (if t.toList.all (·.toNat < 128) then "str_ascii_iterator" else "str_iterator") (t.toList.map String.singleton)), s) | .px _ => r (pxIter_ N m) s | m => pop "iter" [enc m] s
      hash := fun m s => match m with | .map _ "frozendict" _ => (.ok (-999), s) | .s _ => (.ok (-999), s) | .map _ _ _ => (te s!"unhashable type: '{tname m}'", s) | .px _ => r (pxHash_ N m) s | m => map' asInt (pop "hash" [enc m] s)
      str := fun m s => match m with | .s _ => (.ok m, s) | .px _ => r (pxStr_ N m) s | .x _ => pop "str" [enc m] s | m => map' .s (repr m s)
      repr := repr, richCompare := compare
      dictCopy := fun m s => match m with | .map _ _ l => (.ok (.map 0 "dict" l), s) | _ => (te "?", s)
      newProxy := fun m s => (.px m, s) }

/-! ### property -/
def getP (n : Nat) (s : St) : String × Fields V × Option V := (s.props.lookup n).getD ("property", ⟨none, none, none, none, none, false⟩, none)
def putP (n : Nat) (r : String × Fields V × Option V) (s : St) : St := { s with props := if (s.props.lookup n).isSome then s.props.map fun q => if q.1 = n then (n, r) else q else s.props ++ [(n, r)] }
def pn : V → Nat | .p n => n | _ => 0
def prT (c : Case) (s : St) : V → String
  | .p n => (getP n s).1 | v => let _ := c; tname v
/-- getattr() of a function -/
def getA (c : Case) (act : T → St → Except X V × St) (o : V) (a : String) (s : St) : Except X V × St := match o with
  | .x k => (match (c.attrs.lookup k).bind (·.lookup a) with | none => (err "AttributeError" a, write "attr" [enc o, a] s) | some t => act t (write "attr" [enc o, a] s))
  | _ => (.ok .none, s)
def pr (c : Case) : Nat → PrEnv V X St
  | 0 => { none := .none, ofBool := .b, isAttrErr := isAttr, fields := fun _ _ => ⟨none, none, none, none, none, false⟩, put := fun _ _ s => s, exact := fun _ => false, isProperty := fun _ _ => false, typeOf := fun _ _ => .none, qualName := fun _ _ => none, repr := fun _ s => (te "DEPTH", s), optAttr := fun _ _ s => (te "DEPTH", s), setAttr := fun _ _ _ s => (te "DEPTH", s), isTrue := fun _ s => (te "DEPTH", s), call := fun _ _ s => (te "DEPTH", s) }
  | n + 1 =>
    let N := pr c n
    let act (t : T) (s : St) : Except X V × St := match t with
      | .act "init" v => match done ((prInit_ N (.p 1) (some v) none none (some (.s "d"))).run 50 s) s with | (.ok _, s) => (.ok v, s) | (.error e, s) => (.error e, s)
      | .act "name" v => match done ((prSetName_ N (.p 1) [.none, v]).run 50 s) s with | (.ok _, s) => (.ok v, s) | (.error e, s) => (.error e, s)
      | t => (plain t, s)
    let pop (f : String) (args : List V) (s : St) : Except X V × St := let (t, s) := next (write f (args.map enc) s); act t s
    { none := .none, ofBool := .b, isAttrErr := isAttr
      fields := fun p s => (getP (pn p) s).2.1
      put := fun p F s => let o := getP (pn p) s; putP (pn p) (o.1, F, o.2.2) s
      exact := fun p => match c.names[pn p - 1]? with | some k => k = "property" | none => c.names.head? = some "property"
      isProperty := fun p _ => match p with | .p _ => true | _ => false
      typeOf := fun p s => .odd (getP (pn p) s).1
      qualName := fun o s => some (.s (if o = .odd "Quote" then "it's" else prT c s o))
      repr := fun v s => match v with | .s t => (.ok (rs t), s) | .none => (.ok "None", s) | .i v => (.ok (toString v), s) | v => map' asStr (pop "repr" [v] s)
      optAttr := fun o a s => match o with
        | .x k =>
          let s := write "attr" [enc o, a] s
          (match (c.attrs.lookup k).bind (·.lookup a) with
          | none => (.ok none, s)
          | some t => match act t s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e then (.ok none, s) else (.error e, s))
        | _ => (.ok (if a = "__doc__" then some .none else none), s)
      setAttr := fun p _ v s => match (getP (pn p) s).1 with
        | "PSub" | "PNew" => let o := getP (pn p) s; (.ok (), putP (pn p) (o.1, o.2.1, some v) s)
        | "PSlots" => (err "AttributeError" "'PSlots' object attribute '__doc__' is read-only", s)
        | _ => map' (fun _ => ()) (pop "setattr" [p, v] s)
      isTrue := fun v s => match v with | .x _ => map' truth (pop "bool" [v] s) | v => (.ok (truth v), s)
      call := fun f l s => match f with
        | .x _ => pop "call" (f :: l) s
        | .odd "Property" =>
          let j := s.props.length + 1
          let s := putP j ("Property", ⟨none, none, none, none, none, false⟩, none) s
          (match done ((pyInit N (getA c fun t s => (plain t, s)) (.p j) (l.getD 0 .none) (l.getD 1 .none) (l.getD 2 .none) (l.getD 3 .none)).run 50 s) s with | (.ok _, s) => (.ok (.p j), s) | (.error e, s) => (.error e, { s with props := s.props.take (j - 1) }))
        | .odd "PNew" => pop "new" l s
        | .odd k => if k = "property" ∨ k = "PSub" ∨ k = "PSlots" ∨ k = "PSet" then
            let j := s.props.length + 1
            let s := putP j (k, ⟨none, none, none, none, none, false⟩, none) s
            (match done ((prInit_ N (.p j) l[0]? l[1]? l[2]? l[3]?).run 50 s) s with | (.ok _, s) => (.ok (.p j), s) | (.error e, s) => (.error e, if s.log.any (fun e => (e.getArrVal? 1 >>= (·.getArrVal? 0)).toOption == some (enc (.p j))) then s else { s with props := s.props.take (j - 1) }))
          else (te s!"'{k}' object is not callable", s)
        | f => (te s!"'{prT c s f}' object is not callable", s) }

/-! ### Descriptors -/
def isSub (a b : V) : Bool := a == b || b == .cls 3 || (a == .cls 1 && b == .cls 0)
def dn : V → Nat | .d n => n | .w n _ => n | _ => 0
def rec' (s : St) (d : V) : Rec := s.descrs.getD (dn d - 1) ⟨.classMethod ⟨"?", 0, 0, none⟩, .none, none, none⟩
def upd (d : V) (f : Rec → Rec) (s : St) : St := { s with descrs := s.descrs.mapIdx fun i r => if i + 1 = dn d then f r else r }
def typeOf : V → V | .obj n => .cls n | .cls 4 => .odd "Meta" | .cls _ => .odd "type" | .odd t => .odd t | v => .odd (tname v)
def convName : Nat → String | 1 => "var" | 3 => "varkw" | 0x80 => "fast" | 0x82 => "fastkw" | 0x282 => "method" | _ => "one"
def namesE (kw : Option (List (V × V))) : Json := match kw with | none => arr ["null"] | some l => arr (l.map fun p => arr [enc p.1, enc p.2])
def startsAt (p l : List Char) : Option (List Char) := if p.isPrefixOf l then some (l.drop p.length) else none
/-- find_signature() and skip_signature() (Objects/typeobject.c:857-898): the signature with its marker cut off, and the text behind it -/
def splitDoc (name doc : String) : Option (String × String) :=
  let last := (name.splitOn ".").getLastD name
  match startsAt last.toList doc.toList with
  | some ('(' :: l) =>
    let rec go : List Char → List Char → Option (List Char × List Char)
      | _, [] => none
      | acc, c :: l => match startsAt ")\n--\n\n".toList (c :: l) with
        | some r => some ((')' :: acc).reverse, r)
        | none => if c = '\n' ∧ l.head? = some '\n' then none else go (c :: acc) l
    (go [] ('(' :: l)).map fun p => (String.ofList p.1, String.ofList p.2)
  | _ => none
def sigOf (flags : Nat) : Option String := match flags - (flags &&& 0x40) with
  | 4 => some "($self, /)" | 0x14 => some "($type, /)" | 0x24 => some "()" | 8 => some "($self, object, /)" | 0x18 => some "($type, object, /)" | 0x28 => some "(object, /)" | _ => none

/-- The descriptors do not change in the fields that DsEnv takes for constant; `s0` is the state in which the operation begins. -/
def dsB (c : Case) (s0 : St) (reprOf : V → String) (qualOf : V → St → Except X V × St) : DsEnv V X St :=
    let R := rec' s0
    let tp (v : V) : String := match v with | .cls 3 => "object" | .cls k => c.names.getD k "?" | v => tname v
    let pop (f : String) (args : List Json) (s : St) : Except X V × St :=
      let (t, s) := next (write f args s)
      match t with
      | .act "qual" v => (match qualOf (.d 1) s with | (.ok q, s) => (.ok v, write "again" [enc q] s) | r => r)
      | t => (plain t, s)
    let str (x : V) (s : St) : Except X String × St := match x with | .ssub _ => map' asStr (pop "str" [enc x] s) | x => (.ok (asStr x), s)
    { none := .none, objectT := .cls 3
      dType := fun d => (R d).type, dName := fun d => (R d).name
      dMethod := fun d => match (R d).body with | .method m _ => m | .classMethod m => m | _ => ⟨"?", 0, 0, none⟩
      dMember := fun d => match (R d).body with | .member m => m | _ => ⟨"?", 0, 0, 0, none⟩
      dGetset := fun d => match (R d).body with | .getset m => m | _ => ⟨"?", none, none, none, 0⟩
      dBase := fun d => match (R d).body with | .wrapper m _ => m | _ => ⟨"?", 0, 0, none⟩
      dWrapped := fun d => match (R d).body with | .wrapper _ w => w | _ => 0
      qual := fun d s => (rec' s d).qual, setQual := fun d q s => upd d (fun r => { r with qual := q }) s
      wDescr := fun w => .d (dn w), wSelf := fun w => match w with | .w _ v => v | v => v
      chars := fun v => match v with | .s t => some t | .ssub t => some t | _ => none
      typeOf := fun v _ => typeOf v, tpName := fun t _ => tp t
      isType := fun v => match v with | .cls _ => true | .odd _ => true | _ => false
      isSubtype := fun a b _ => isSub a b
      hasSet := fun t _ => ["property", "SetOnly", "DelOnly", "Both", "member_descriptor", "getset_descriptor"].any fun k => t == .odd k
      isDict := fun v => match v with | .map _ k _ => k = "dict" ∨ k = "OrderedDict" | _ => false
      dictLen := fun v _ => match v with | .map _ _ l => l.length | _ => 0
      address := fun v => match v with | .obj n => 1000 + n | _ => 999
      newCMethod := fun m t cl s => let _ := m; (.ok (.cm 1 t (cl.getD .ni)), s)
      audit := fun e o a s => map' (fun _ => ()) (pop "audit" [e, enc o, a] s)
      memberGet := fun o m s => match o with
        | .obj n => (match s.slots.lookup n with | some v => (.ok v, s) | none => if m.type = 16 then (err "AttributeError" s!"'{tp (.cls n)}' object has no attribute '{m.name}'", s) else (.ok .none, s))
        | _ => (te "?", s)
      memberSet := fun o m v s => match o with
        | .obj n =>
          if m.flags &&& 1 ≠ 0 then (err "AttributeError" "readonly attribute", s) else
          let rest := s.slots.filter (·.1 ≠ n)
          (match v with
          | some v => (.ok (), { s with slots := (n, v) :: rest })
          | none => if (s.slots.lookup n).isNone ∧ m.type = 16 then (err "AttributeError" m.name, s) else (.ok (), { s with slots := rest }))
        | _ => (te "?", s)
      callGet := fun _ o cl s => pop "get" [enc o, cl] s
      callSet := fun _ o v cl s => map' (fun _ => ()) (pop "set" [enc o, optE v, cl] s)
      functionStr := fun f s => match qualOf f s with | (.ok q, s) => map' (· ++ "()") (str q s) | (.error e, s) => if isAttr e then (.ok (reprOf f), s) else (.error e, s)
      enter := fun s => if s.deep then (.error (.py "RecursionError" "#0"), s) else (.ok (), s)
      callVar := fun _ x l s => pop "var" [enc x, listE l] s
      callVarKw := fun _ x l k s => pop "varkw" [enc x, listE l, match k with | none => arr ["null"] | some _ => arr ["fresh", namesE k]] s
      callFast := fun _ x l s => pop "fast" [enc x, listE l] s
      callFastKw := fun _ x l k s => pop "fastkw" [enc x, listE l, namesE k] s
      callMethod := fun _ x cl l k s => pop "method" [enc x, enc cl, listE l, namesE k] s
      callOne := fun _ x a s => pop "one" [enc x, optE a] s
      callObj := fun f l k s => match f, (R (.d 1)).body with
        | .cm _ self cl, .classMethod m =>
          let kw := match k with | some (.map _ _ []) => none | some (.map _ _ l) => some (l.map fun p => (V.s p.1, V.i p.2)) | _ => none
          (match m.flags &&& 0x28F with
          | 3 => pop "varkw" [enc self, listE l, optE k] s
          | 0x282 => pop "method" [enc self, enc cl, listE l, namesE kw] s
          | _ => pop "fastkw" [enc self, listE l, namesE kw] s)
        | _, _ => (te "?", s)
      callWrap := fun _ x l w s => pop "wrap" [enc x, listE l, w] s
      callWrapKw := fun _ x l w k s => pop "wrapkw" [enc x, listE l, w, optE k] s
      internalDoc := fun n d s => (.ok (match d with | none => .none | some d => let t := match splitDoc n d with | some p => p.2 | none => d; if t = "" then .none else .s t), s)
      textSignature := fun n d f s => (.ok (match d.bind (splitDoc n) with | some p => .s p.1 | none => match sigOf f with | some t => .s t | none => .none), s)
      fromC := fun t s => (.ok (.s t), s), intern := fun t s => (.ok (.s t), s)
      getAttr := fun t _ s => match t with | .cls 4 => pop "qualname" [enc t] s | t => (.ok (.s (tp t)), s)
      str := str, newStr := fun t s => (.s t, s)
      newDescr := fun b t n s => (.d (s.descrs.length + 1), { s with descrs := s.descrs ++ [⟨b, t, some n, none⟩] })
      newWrapper := fun d x s => (.w (dn d) x, s) }

def ds (c : Case) (s0 : St) : Nat → DsEnv V X St
  | 0 => dsB c s0 (fun _ => "?") fun _ s => (te "DEPTH", s)
  | n + 1 => dsB c s0 (fun d => match (methodRepr_ (ds c s0 n) d).run 9 s0 with | some (.ok t, _) => t | _ => "?") fun d s => done ((qualname_ (ds c s n) d).run 50 s) s

/-! ### Cases -/
def mapsJ (j : Json) : D (List (String × List (String × Int))) := list (fun p => do match (← p.getArr?).toList with
  | [k, l] => return (← k.getStr?, ← list (fun q => do match (← q.getArr?).toList with | [k, v] => (match (← v.getStr?).toInt? with | some i => return (← k.getStr?, i) | none => .error "int") | _ => .error "pair") l)
  | _ => .error "map") j
partial def valJ (maps : List (String × List (String × Int))) (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "ni", [] => return .ni
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "s", [v] => return .s (← v.getStr?)
    | "ssub", [v] => return .ssub (← v.getStr?)
    | "x", [v] => return .x (← v.getNat?)
    | "odd", [v] => return .odd (← v.getStr?)
    | "m", [v] => let n ← v.getNat?; match maps[n - 1]? with | some (k, l) => return .map n k l | none => .error "map"
    | "px", [v] => return .px (← valJ maps v)
    | "p", [v] => return .p (← v.getNat?)
    | "cls", [v] => return .cls (← v.getNat?)
    | "obj", [v] => return .obj (← v.getNat?)
    | "d", [v] => return .d (← v.getNat?)
    | s, _ => .error ("val " ++ s)
def optJ (maps : List (String × List (String × Int))) (j : Json) : D (Option V) := do if (← j.getArr?)[0]! == ("null" : Json) then return none else return some (← valJ maps j)
def tapeJ (maps : List (String × List (String × Int))) (j : Json) : D T := do
  match (← j.getArr?).toList with
  | [t, k, n] => match (← t.getStr?) with | "raise" => return .raise (← k.getStr?) (← n.getNat?) | "do" => return .act (← k.getStr?) (← valJ maps n) | _ => return .val (← valJ maps j)
  | _ => return .val (← valJ maps j)
def res (out : α → Json) (r : Except X α × St) : Json × St := match r with | (.ok v, s) => (out v, s) | (.error e, s) => (encX (.out e), s)
def goPx (j : Json) : D Json := do
  let maps ← mapsJ (← field j "maps")
  let s : St := { tape := ← list (tapeJ maps) (← field j "tape") }
  let args ← list (valJ maps) (← field j "args")
  let N := px 9
  let p := args.headD .none
  let q := args.getD 1 .none
  let r {α : Type} (out : α → Json) (m : L X St α) : D (Json × St) := return res out (done (m.run 50 s) s)
  let int := fun (i : Int) => arr ["i", toString i]
  let (v, s) ← match ← getStr j "op" with
    | "len" => r int (pxLen_ N p) | "getitem" => r enc (pxGetitem_ N p q) | "or" => r enc (pxOr_ N p q) | "ror" => r enc (pxOr_ N q p) | "ior" => r enc (pxIor_ N p q)
    | "contains" => r (fun b => arr ["b", b]) (pxContains_ N p q) | "get" => r enc (pxGet_ N p args.tail)
    | "keys" => r enc (pxKeys_ N p) | "values" => r enc (pxValues_ N p) | "items" => r enc (pxItems_ N p) | "copy" => r enc (pxCopy_ N p) | "reversed" => r enc (pxReversed_ N p)
    | "iter" => r enc (pxIter_ N p) | "hash" => r int (pxHash_ N p) | "str" => r enc (pxStr_ N p) | "repr" => r (fun t => arr ["s", t]) (pxRepr_ N p)
    | "eq" => r enc (pxCompare_ N p q .eq) | "ne" => r enc (pxCompare_ N p q .ne) | "lt" => r enc (pxCompare_ N p q .lt) | "le" => r enc (pxCompare_ N p q .le) | "gt" => r enc (pxCompare_ N p q .gt) | "ge" => r enc (pxCompare_ N p q .ge)
    | "new" => r enc (pxNew_ N .none p) | "capi" => r enc (dictProxyNew_ N p)
    | t => .error ("op " ++ t)
  return Json.mkObj [("ok", arr [v, .arr s.log])]
def propE (r : Nat × String × Fields V × Option V) : Json := let F := r.2.2.1; arr [r.2.1, optE F.fget, optE F.fset, optE F.fdel, optE F.doc, optE F.name, F.getterDoc, optE r.2.2.2]
def goPr (j : Json) : D Json := do
  let attrs ← list (fun p => do match (← p.getArr?).toList with | [n, l] => return (← n.getNat?, ← list (fun q => do match (← q.getArr?).toList with | [k, v] => return (← k.getStr?, ← tapeJ [] v) | _ => .error "attr") l) | _ => .error "attrs") (← field j "attrs")
  let propJ (q : Json) : D (String × Fields V × Option V) := do match (← q.getArr?).toList with
    | [k, a, b, d, e, f, g, h] => return (← k.getStr?, ⟨← optJ [] a, ← optJ [] b, ← optJ [] d, ← optJ [] e, ← optJ [] f, ← g.getBool?⟩, ← optJ [] h)
    | _ => .error "prop"
  let props ← list propJ (← field j "props")
  let c : Case := { attrs := attrs, names := props.map (·.1) }
  let s : St := { tape := ← list (tapeJ []) (← field j "tape"), props := props.mapIdx fun i r => (i + 1, r) }
  let args ← list (optJ []) (← field j "args")
  let N := pr c 9
  let p := V.p 1
  let a (i : Nat) : Option V := (args[i]?).join
  let v (i : Nat) : V := (a i).getD .none
  let r {α : Type} (out : α → Json) (m : L X St α) : D (Json × St) := return res out (done (m.run 50 s) s)
  let u := fun (_ : Unit) => enc .none
  let ga := getA c fun t s => (plain t, s)
  let op ← getStr j "op"
  let (x, s) ← match if (props.map (·.1)).head? = some "Property" then "py" ++ op else op with
    | "pyget" => r enc (pyGet N p (v 0)) | "pyset" => r u (match a 1 with | some x => pySet N p (v 0) x | none => pyDelete N p (v 0))
    | "pygetter" => r enc (pyGetter N p (v 0)) | "pysetter" => r enc (pySetter N p (v 0)) | "pydeleter" => r enc (pyDeleter N p (v 0)) | "pyinit" => r u (pyInit N ga p (v 0) (v 1) (v 2) (v 3))
    | "get" => r enc (prGet_ N p (a 0)) | "set" => r u (prSet_ N p (v 0) (a 1))
    | "getter" => r enc (prGetter_ N p (v 0)) | "setter" => r enc (prSetter_ N p (v 0)) | "deleter" => r enc (prDeleter_ N p (v 0))
    | "set_name" => r enc (prSetName_ N p (args.map (·.getD .none))) | "init" => r u (prInit_ N p (a 0) (a 1) (a 2) (a 3))
    | "get_name" => r enc (prGetName_ N p) | "put_name" => r u (prPutName_ N p (a 0)) | "abstract" => r enc (prAbstract_ N p)
    | t => .error ("op " ++ t)
  return Json.mkObj [("ok", arr [x, .arr s.log, arr (s.props.map propE)])]
def strO (j : Json) : D (Option String) := if j.isNull then return none else return some (← j.getStr?)
def makeD (N : DsEnv V X St) (kind : String) (type : V) (name : String) (flags : Nat) (doc : Option String) (x y : Nat) : L X St V := match kind with
  | "method" => newMethod_ N type ⟨name, 1, flags, doc⟩
  | "classmethod" => newClassMethod_ N type ⟨name, 1, flags, doc⟩
  | "member" => newMember_ N type ⟨name, x, y, flags, doc⟩
  | "getset" => newGetSet_ N type ⟨name, if flags &&& 1 ≠ 0 then some 1 else none, if flags &&& 2 ≠ 0 then some 1 else none, doc, x⟩
  | _ => newWrapperDescr_ N type ⟨name, 1, flags, doc⟩ x
def kwJ (j : Json) : D (Option (List (V × V))) := do if j.isNull then return none else
  return some (← list (fun q => do match (← q.getArr?).toList with | [k, v] => return (← valJ [] k, ← valJ [] v) | _ => .error "kw") j)
def reprOf (N : DsEnv V X St) (r : Rec) (d : V) : L X St String := match r.body with | .method _ _ => methodRepr_ N d | .classMethod _ => methodRepr_ N d | .member _ => memberRepr_ N d | .getset _ => getsetRepr_ N d | .wrapper _ _ => wrapperdescrRepr_ N d
def docOf (N : DsEnv V X St) (r : Rec) (d : V) : L X St V := match r.body with | .method _ _ => methodDoc_ N d | .classMethod _ => methodDoc_ N d | .member _ => memberDoc_ N d | .getset _ => getsetDoc_ N d | .wrapper _ _ => wrapperdescrDoc_ N d
def sigOfD (N : DsEnv V X St) (r : Rec) (d : V) : L X St V := match r.body with | .method _ _ => methodSignature_ N d | .classMethod _ => methodSignature_ N d | .wrapper _ _ => wrapperdescrSignature_ N d | _ => fail "AttributeError" "__text_signature__"
def callD (N : DsEnv V X St) (r : Rec) (d : V) (args : List V) (kw : Option (List (V × V))) : L X St V := match r.body with
  | .method _ .varargs => callVarargs_ N d args kw | .method _ .varargsKw => callVarargsKw_ N d args kw | .method _ .fast => callFast_ N d args kw | .method _ .fastKw => callFastKw_ N d args kw
  | .method _ .noargs => callNoargs_ N d args kw | .method _ .one => callO_ N d args kw | .method _ .method => callMethodKw_ N d args kw | _ => fail "TypeError" "no vectorcall"
def goDs (j : Json) : D Json := do
  let c : Case := { names := ← list (·.getStr?) (← field j "names") }
  let maps ← mapsJ (← field j "maps")
  let mut s : St := { tape := ← list (tapeJ maps) (← field j "tape"), slots := ← list (fun p => do match (← p.getArr?).toList with | [n, v] => return (← n.getNat?, ← valJ [] v) | _ => .error "slot") (← field j "slots"), deep := (j.getObjVal? "deep").isOk }
  let mut out : List Json := []
  let str := fun (t : String) => arr ["s", t]
  let u := fun (_ : Unit) => enc .none
  let kind ← getStr j "kind"
  let (x, s') := res enc (done ((makeD (ds c s 0) kind (← valJ [] (← field j "type")) (← getStr j "name") (← (← field j "flags").getNat?) (← strO (← field j "doc")) (← (← field j "x").getNat?) (← (← field j "y").getNat?)).run 50 s) s)
  s := s'
  out := [x]
  if s.descrs ≠ [] then
    for o in (← (← field j "ops").getArr?) do
      let N := ds c s 4
      let d := V.d 1
      let R := rec' s d
      let l ← o.getArr?
      let a (i : Nat) : D (Option V) := match l[i]? with | some v => optJ maps v | none => return none
      let v (i : Nat) : D V := return (← a i).getD .none
      let vs (i : Nat) : D (List V) := match l[i]? with | some v => list (valJ maps) v | none => return []
      let r {α : Type} (out : α → Json) (m : L X St α) : D (Json × St) := return res out (done (m.run 50 s) s)
      let (x, s') ← match ← l[0]!.getStr? with
        | "repr" => r str (reprOf N R d)
        | "doc" => r enc (docOf N R d) | "sig" => r enc (sigOfD N R d) | "qualname" => r enc (qualname_ N d)
        | "rename" => let n ← a 1; pure (enc .none, upd d (fun r => { r with name := n }) s)
        | "get" => let a1 ← a 1; let a2 ← a 2; r enc (match R.body with | .classMethod _ => classmethodGet_ N d a1 a2 | .member _ => memberGet_ N d a1 | _ => getsetGet_ N d a1)
        | "set" => let v1 ← v 1; let a2 ← a 2; r u (match R.body with | .member _ => memberSet_ N d v1 a2 | _ => getsetSet_ N d v1 a2)
        | "vcall" => r enc (callD N R d (← vs 1) (← kwJ l[2]!))
        | "tcall" => let v1 ← vs 1; let a2 ← a 2; r enc (match R.body with | .classMethod _ => classmethodCall_ N d v1 a2 | _ => wrapperdescrCall_ N d v1 a2)
        | "wrapper" => r enc (wrapperNew_ N d (← v 1)) | "wrepr" => r str (wrapperRepr_ N (.w 1 (← v 1))) | "wobjclass" => r enc (wrapperObjclass_ N (.w 1 (← v 1))) | "wname" => r enc (wrapperName_ N (.w 1 (← v 1)))
        | "wdoc" => r enc (wrapperDoc_ N (.w 1 (← v 1))) | "wsig" => r enc (wrapperSignature_ N (.w 1 (← v 1))) | "wqualname" => r enc (wrapperQualname_ N (.w 1 (← v 1)))
        | "wcall" => r enc (wrapperCall_ N (.w 1 (← v 1)) (← vs 2) (← a 3))
        | t => .error ("op " ++ t)
      s := s'
      out := out ++ [x]
  return Json.mkObj [("ok", arr [arr out, .arr s.log, arr (s.descrs.map fun r => arr [enc r.type, optE r.name, optE r.qual]), arr ([0, 1, 2, 4].map fun n => optE (s.slots.lookup n))])]
def goReal (j : Json) : D Json := do
  let kind ← getStr j "kind"
  let c : Case := { names := [← getStr j "qualname"] }
  let s : St := { tape := [] }
  let isObj := (← getStr j "type") = "object"
  let t := if isObj then V.cls 3 else .cls 0
  let mk := makeD (ds c s 0) kind t (← getStr j "name") (← (← field j "flags").getNat?) (← strO (← field j "doc")) 0 0
  let (_, s) := done (mk.run 50 s) s
  let N := { ds c s 4 with tpName := fun _ _ => (match getStr j "type" with | .ok t => t | _ => "?") }
  let R := rec' s (.d 1)
  let r {α : Type} (out : α → Json) (m : L X St α) : Json := (res out (done (m.run 50 s) s)).1
  return Json.mkObj [("ok", arr ([r (fun t => arr ["s", t]) (reprOf N R (.d 1)), r enc (docOf N R (.d 1)), r enc (sigOfD N R (.d 1)), r enc (qualname_ N (.d 1))]))]
def handler : Handler := fun fn j => match fn with
  | "px" => some (goPx j)
  | "pr" => some (goPr j)
  | "ds" => some (goDs j)
  | "real" => some (goReal j)
  | "isdata" => some do let v ← valJ [] (← field j "x"); return Json.mkObj [("ok", match (isData_ (ds {} { tape := [] } 1) v).run 9 { tape := [] } with | some (.ok b, _) => (b : Json) | _ => "?")]
  | _ => none
end PyLean.CoreLibs.Dsc.Diff
