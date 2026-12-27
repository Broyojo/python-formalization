import PyLean.TextLibs.Em.Str
import PyLean.TextLibs.Em.Addr2
import PyLean.TextLibs.Em.Date

/-!
The worlds in which the bodies of Lib/email/_parseaddr.py run. Scripted: `adS` for the parser, `dtS` for the dates. Real: in `adW` `self` is an
`AddrlistClass` or `AddressList` whose methods are the bodies of Addr.lean and Addr2.lean, in `dtQ` the tables and builtins of the dates are the real ones.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

/-- `sep.join(l)` for a list of objects. -/
def joinV (sep : PStr) (l : List V) : JM St V V :=
  match badItem 0 l with
  | some (k, v) => typeErr s!"sequence item {k}: expected str instance, {v.typeName} found"
  | none => pure (.str (joinT sep (l.map fun v => match v with | .str u => u | _ => [])))

/-- The items of an iterator until it ends. -/
def drain (i : V) : Nat → List V → JM St V (List V)
  | 0, _ => raise .fuel
  | n + 1, l => do
    match ← tapeNext i with
    | none => pure l
    | some a => drain i n (l ++ [a])

/-- `sep.join(x)` for any object; the iterator is itself asked for one, by `list(it)`. -/
def joinAny (sep : PStr) (x : V) : JM St V V :=
  match x with
  | .list l | .tup l => joinV sep l.items
  | .str t => joinV sep (t.map fun c => .str [c])
  | .ext _ => do
    let i ← fun s => match tpIter x s with
      | (.error e, s) => if tpExcIs "TypeError" e then typeErr "can only join an iterable" s else (.error e, s)
      | r => r
    let i ← tpIter i
    let l ← drain i 1000 []
    joinV sep l
  | _ => typeErr "can only join an iterable"

/-- `(a + '%s' + b) % v` -/
def pctOne (f : PStr) (v : V) : JM St V V :=
  let one (a : V) : JM St V V := .str <$> pctGo (f.length + 1) f [a] []
  match v with
  | .tup t => match t.items with
    | [] => typeErr "not enough arguments for format string (got 0)"
    | [a] => one a
    | a :: _ => do let _ ← one a; typeErr "not all arguments converted during string formatting"
  | a => one a

/-- `x in l` for a list: every item is compared with `x` until one is equal. -/
def inList (x : V) : List V → JM St V Bool
  | [] => pure false
  | a :: l => do if ← tapeTruth (← tapeEq a x) then return true else inList x l

def adS : XWorld St V := { em with
  op := fun o l => match o, l with
    | .meth "join", [.str sep, x] => joinAny sep x
    | .contains, [.list l, x] => do return .bool (← inList x l.items)
    | .add, [.list a, .list b] => pure (.list (.chain (a.items ++ b.items)))
    | _, _ => emOp o l
  prim := fun name l => match name, l with
    | "%", [.str f, v] => pctOne f v
    | ">=", [.str a, .str b] => pure (.bool (!lexLt natLt a b))
    | ">", [.str a, .str b] => pure (.bool (lexLt natLt b a))
    | "<", [.str a, .str b] => pure (.bool (lexLt natLt a b))
    | _, _ => emPrim name l
  getattr := fun o k => match o, k with
    | .list _, "append" | .list _, "remove" => pure (.bound o k)
    | _, _ => em.getattr o k
  call := fun f args => match f, args with
    | .bound (.list _) "append", [_] => pure .none
    | .bound (.list l) "remove", [x] => do if ← inList x l.items then return .none else raise (.py (.valueError "list.remove(x): x not in list"))
    | _, _ => em.call f args }

/-! ### Dates: a list of the function is `it k`, its items are the entry `k` of the state -/

def own : V → JM St V V
  | .list t => newIter t.items
  | v => pure v
def snapL (s : St) : V → V
  | .it k => .list (.chain (s.its.getD k []))
  | v => v
def cell (k : Nat) : JM St V (List V) := fun s => (.ok (s.its.getD k []), s)
def putCell (k : Nat) (l : List V) : JM St V V := fun s => (.ok .none, { s with its := s.its.set k l })

def monthNames : List PStr := ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec",
  "january", "february", "march", "april", "may", "june", "july", "august", "september", "october", "november", "december"].map cs
def dayNames : List PStr := ["mon", "tue", "wed", "thu", "fri", "sat", "sun"].map cs
def zones : List (PStr × Int) := [("UT", 0), ("UTC", 0), ("GMT", 0), ("Z", 0), ("AST", -400), ("ADT", -300), ("EST", -500), ("EDT", -400), ("CST", -600),
  ("CDT", -500), ("MST", -700), ("MDT", -600), ("PST", -800), ("PDT", -700)].map fun p => (cs p.1, p.2)

/-- The tables: scripted, and as they stand. -/
def tabS (o : Op) (n : String) (x : V) : JM St V V :=
  match o with
  | .contains => step "contains" [.glob n, x]
  | .item => step "item" [.glob n, x]
  | .meth m => do let f ← step "get" [.glob n, .glob m]; tapeCall f [x]
  | _ => outside
def tabQ (o : Op) (n : String) (x : V) : JM St V V :=
  match o, n, x with
  | .contains, "_daynames", .str t => pure (.bool (dayNames.contains t))
  | .contains, "_monthnames", .str t => pure (.bool (monthNames.contains t))
  | .contains, "_timezones", .str t => pure (.bool (zones.any fun p => p.1 = t))
  | .meth "index", "_monthnames", .str t => pure (.int (monthNames.idxOf t))
  | .item, "_timezones", .str t => match zones.find? fun p => p.1 = t with
    | some p => pure (.int p.2)
    | none => outside
  | _, _, _ => outside

def dt (base : XWorld St V) (tab : Op → String → V → JM St V V) : XWorld St V := { base with
  op := fun o l => match o, l with
    | .contains, [.glob n, x] => tab o n x
    | .item, [.glob n, x] => tab o n x
    | .meth "index", [.glob n, x] => tab o n x
    | .item, [.it k, .int i] => do itemAt (← cell k) i "list"
    | .slice, [.it k, i, j] => do
      let l ← cell k
      let i ← boundOf 0 i
      let j ← boundOf l.length j
      newIter (cut l i j)
    | .add, [.tup a, .tup b] => pure (.tup (.chain (a.items ++ b.items)))
    | .add, [.it a, .it b] => do newIter ((← cell a) ++ (← cell b))
    | .add, [.it _, v] => typeErr s!"can only concatenate list (not \"{v.typeName}\") to list"
    | .meth "append", [.it k, v] => do putCell k ((← cell k) ++ [v])
    | .meth "split", l => do own (← base.op o l)
    | .slice, l => do own (← base.op o l)
    | .add, l => fun s => (do own (← base.op o (l.map (snapL s)))) s
    | _, l => base.op o l
  prim := fun name l => match name, l with
    | "delitem", [.it k, .int 0] => do
      match ← cell k with
      | [] => raise (.py (.indexError "list assignment index out of range"))
      | _ :: l => putCell k l
    | "delitem", [o, i] => if o.isExt then step "delitem" [o, i] else outside
    | "setitem", [.it k, .int i, v] => do
      let l ← cell k
      if 0 ≤ i ∧ i < l.length then putCell k (l.set i.toNat v) else raise (.py (.indexError "list assignment index out of range"))
    | "setslice", [.it k, .int i, .none, .list v] => do
      let l ← cell k
      putCell k (l.take (sliceBound l.length i) ++ v.items)
    | "setslice", [o, i, j, v] => if o.isExt then step "setslice" [o, i, j, v] else outside
    | "-=", [a, b] => tapeSub a b
    | _, _ => base.prim name l
  call := fun f args s => (do own (← base.call f (args.map (snapL s)))) s
  truth := fun v => match v with
    | .it k => do return (← cell k) ≠ []
    | _ => base.truth v
  isinst := fun v c s => base.isinst (snapL s v) c s
  unpack := fun n v => match v with
    | .it k => do ckUnpackSeq n (← cell k)
    | _ => base.unpack n v }

def dtS : XWorld St V := dt adS tabS

def dtCall (below : String → V → JM St V V) (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .glob "tuple", [.list l] => pure (.tup l)
  | .glob "_parsedate_tz", [a] => below "_parsedate_tz" a
  | .glob "parsedate_tz", [a] => below "parsedate_tz" a
  | _, _ => emBuiltin f args
/-- `_parsedate_tz` runs on builtins; `parsedate_tz` and `parsedate` call the one before them. -/
def dtQ0 : XWorld St V := dt { emR0 with call := dtCall fun _ _ => outside } tabQ
def dtQ1 : XWorld St V := dt { emR0 with call := dtCall fun _ a => fun s => match parsedateTzP dtQ0 a s with
  | (.ok v, s) => (.ok (snapL s v), s)
  | r => r } tabQ
def dtQ : XWorld St V := dt { emR0 with call := dtCall fun _ a => parsedateTz1P dtQ1 a } tabQ

/-! ### The parser on a text -/

/-- `self`: its field and position, and the lists of comments, of which `cl` is `self.commentlist`. A list and an iterator are `it k`. -/
structure Ps where
  field : PStr
  pos : Int := 0
  cl : Nat := 0
  heap : List (List V) := [[]]

def me : V := .glob "self"
/-- An operation that reads and changes nothing of the parser. -/
def pureP {α : Type} (m : JM St V α) : JM Ps V α := fun s => ((m { tape := [] }).1, s)

def attrP (k : String) (s : Ps) : V :=
  match k with
  | "field" => .str s.field
  | "pos" => .int s.pos
  | "commentlist" => .it s.cl
  | "LWS" => .str (cs " \t")
  | "FWS" => .str (cs " \t\r\n")
  | "specials" => .str (cs "()<>@,:;.\"[]")
  | "atomends" => .str (cs "()<>@,:;.\"[] \t\r\n")
  | "phraseends" => .str (cs "()<>@,:;\"[] \t\r\n")
  | _ => .none

def allocP (l : List V) (s : Ps) : Nat × Ps := (s.heap.length, { s with heap := s.heap ++ [l] })
def strsOf (l : List V) : List PStr := l.map fun v => match v with | .str u => u | _ => []

def opP (below : String → List V → JM Ps V V) (o : Op) (l : List V) : JM Ps V V :=
  match o, l with
  | .meth name, .glob "self" :: args => below name args
  | .meth "join", [.str sep, .it k] => fun s => (.ok (.str (joinT sep (strsOf (s.heap.getD k [])))), s)
  | .add, [.list a, .list b] => pure (.list (.chain (a.items ++ b.items)))
  | .iter, [.list t] => fun s => let (k, s) := allocP t.items s; (.ok (.it k), s)
  | _, _ => pureP (emOp o l)

/-- The parser with these methods. -/
def adAt (below : String → List V → JM Ps V V) : XWorld Ps V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  bytes := .bytes
  tuple l := .tup (.chain l)
  list l := .list (.chain l)
  glob := .glob
  isNone v := v = .none
  getattr o k := match o with
    | .glob "self" => fun s => (.ok (if k = "getatom" then .bound o k else attrP k s), s)
    | .it n => pure (.bound (.it n) k)
    | _ => raise .fuel
  setattr _ k v := match k, v with
    | "pos", .int i => fun s => (.ok (), { s with pos := i })
    | "commentlist", .it n => fun s => (.ok (), { s with cl := n })
    | "commentlist", .list t => fun s => let (n, s) := allocP t.items s; (.ok (), { s with cl := n })
    | _, _ => raise .fuel
  call f args := match f, args with
    | .bound (.it n) "append", [v] => fun s => (.ok .none, { s with heap := s.heap.set n (s.heap.getD n [] ++ [v]) })
    | .bound (.glob "self") name, args => below name args
    | .glob "len", [.str t] => pure (.int t.length)
    | .glob "quote", [v] => pureP (quoteStrP emR0 v)
    | _, _ => raise .fuel
  op := opP below
  next v := match v with
    | .it k => fun s => match s.heap.getD k [] with
      | [] => (.ok none, s)
      | a :: l => (.ok (some a), { s with heap := s.heap.set k l })
    | _ => raise .fuel
  unpack2 _ := raise .fuel
  truth v := match v with
    | .it k => fun s => (.ok (decide (s.heap.getD k [] ≠ [])), s)
    | _ => pureP (tapeTruth v)
  isinst _ _ := raise .fuel
  callable _ _ := false
  text _ := raise .fuel
  decimal _ _ := raise .fuel
  format _ := raise .fuel
  excIs _ _ := false
  prim name l := match name, l with
    | "%", [.str f, v] => pureP (pctOne f v)
    | _, _ => pureP (emPrim name l)
  exc := tpExc
  unpack _ _ := raise .fuel

def methods (F : Nat) (W : XWorld Ps V) (name : String) (args : List V) : JM Ps V V :=
  match name, args with
  | "gotonext", [] => gotonextP F W me
  | "getaddrlist", [] => getaddrlistP F W me
  | "getaddress", [] => getaddressP F W me
  | "getrouteaddr", [] => getrouteaddrP F W me
  | "getaddrspec", [] => getaddrspecP F W me
  | "getdomain", [] => getdomainP F W me
  | "getdelimited", [a, b, c] => getdelimitedP F W (me, a, b, c)
  | "getquote", [] => getquoteP W me
  | "getcomment", [] => getcommentP W me
  | "getdomainliteral", [] => getdomainliteralP W me
  | "getatom", [] => getatomP F W (me, .none)
  | "getatom", [e] => getatomP F W (me, e)
  | "getphraselist", [] => getphraselistP F W me
  | _, _ => raise .fuel

/-- `n` calls may be open at a time, and a loop makes at most `F` passes. -/
def adW (F : Nat) : Nat → XWorld Ps V
  | 0 => adAt fun _ _ => raise .fuel
  | n + 1 => adAt (methods F (adW F n))

/-- `AddressList(field).addresslist` -/
def addresses (F n : Nat) (field : PStr) : Out Ps V V :=
  if field = [] then (.ok (.list .nil), { field }) else getaddrlistP F (adW F n) me { field }

end PyLean.TextLibs.Em
