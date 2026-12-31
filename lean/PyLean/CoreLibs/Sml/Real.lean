import PyLean.CoreLibs.Sml.Proofs

/-!
The world of the difftest of the three small files: cells, reversed objects and namespaces with subclasses, tuples, str, int, None, dicts and lists of pairs, and objects that log their special methods, can raise there, and can use an iterator up while it asks them for an item.
-/

namespace PyLean.CoreLibs.Sml.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Sml

inductive V | none | ni | b (v : Bool) | i (n : Int) | str (s : String) | ty (n : String) | o (n : Nat) | m (n : Nat) | cell (n : Nat) | rev (n : Nat) | ns (n : Nat) | d (n : Nat) | t (n : Nat) | l (n : Nat) | big
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  deriving DecidableEq
/-- An answer or the class of an exception -/
inductive Act | exc (c : String) | val (v : V)
structure Obj where
  /-- None for an object without __getitem__ -/
  items : Option (List Act)
  /-- `__reversed__` -/
  back : Option Act
  /-- at this index, once: the iterator that was made first is used up, or gets the state 1 -/
  re : Option (Int × Bool)
  repr : Act
  clears : Bool
  group : Nat
  eq : Act
structure St where
  cells : Array (Option V) := #[]
  revs : Array (String × Rev V) := #[]
  nss : Array (String × V) := #[]
  /-- the items, and whether it is a subclass of dict -/
  dicts : Array (List (V × V) × Bool) := #[]
  tups : Array (List V) := #[]
  lists : Array (List (V × V)) := #[]
  lens : Array (Option Nat) := #[]
  fired : List Nat := []
  active : List V := []
  log : Array String := #[]
abbrev M (α : Type) := St → Except X α × St
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def err {α} (c m : String) : M α := fun s => (.error ⟨c, m⟩, s)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def say (t : String) : M Unit := fun s => (.ok (), { s with log := s.log.push t })
def act (a : Act) (w : String) : M V := match a with | .exc c => err c w | .val v => ret v
def runOp {α} (p : L X St α) : M α := fun s => match p.run 1000 s with
  | some (.ok a, s) => (.ok a, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new c m), s) => (.error ⟨c, m⟩, s) | Option.none => (.error ⟨"STEPS", ""⟩, s)
def bigName : String := "a" ++ String.ofList (List.replicate 120 'é')
def longName : String := String.ofList (List.replicate 210 'N')
def nsClass (s : St) (n : Nat) : String := (s.nss.getD n ("", .none)).1
def tpName (x : V) (s : St) : String := match x with
  | .none => "NoneType" | .ni => "NotImplementedType" | .b _ => "bool" | .i _ => "int" | .str _ => "str" | .ty _ => "type" | .o _ => "O" | .m _ => "method" | .cell _ => "cell" | .rev n => (s.revs.getD n ("", ⟨-1, Option.none⟩)).1 | .ns n => nsClass s n
  | .d n => if (s.dicts.getD n ([], false)).2 then "DS" else "dict" | .t _ => "tuple" | .l _ => "list" | .big => bigName
def pre (n : String) : String := if n ∈ ["types.SimpleNamespace", "NoneType", "bool", "int", "str", "type", "method", "cell", "reversed", "dict", "tuple", "list"] then n else "m." ++ n
def dictOf (x : V) (s : St) : List (V × V) := match x with | .d n => (s.dicts.getD n ([], false)).1 | _ => []
/-- One key, whose place stays when it is there already -/
def put (l : List (V × V)) (k v : V) : List (V × V) := if l.any (fun p => p.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
/-- The value of a key; no key comes twice. -/
def look (l : List (V × V)) (k : V) : Option V := l.foldl (fun a p => if p.1 = k then some p.2 else a) Option.none
def seqOf (x : V) (s : St) : List V := match x with | .t n => s.tups.getD n [] | .str t => t.toList.map fun c => .str c.toString | _ => []
def sym : Cmp → String | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!=" | .gt => ">" | .ge => ">="
def ofOrd (o : Ordering) : Cmp → Bool | .lt => o = .lt | .le => o ≠ .gt | .eq => o = .eq | .ne => o ≠ .eq | .gt => o = .gt | .ge => o ≠ .lt
def flip : Cmp → Cmp | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | c => c

section
variable (os : Array Obj) (W : World V X St)
def obj (n : Nat) : Obj := os.getD n ⟨Option.none, Option.none, Option.none, .exc "?", false, 0, .exc "?"⟩
def quote (s : String) : String := s!"'{s}'"
def repr (x : V) : M String := match x with
  | .none => ret "None" | .b v => ret (if v then "True" else "False") | .i v => ret (toString v) | .str s => ret (quote s) | .big => ret "<big>"
  | .o k => thn (say s!"repr o{k}") fun _ => fun (s : St) =>
    let s : St := if (obj os k).clears then match (s.nss.getD 0 ("", V.none)).2 with | V.d n => { s with dicts := s.dicts.modify n fun p => ([], p.2) } | _ => s else s
    match (obj os k).repr with | .exc c => (.error ⟨c, "repr"⟩, s) | .val _ => (.ok s!"<O{k}>", s)
  | .ns _ => runOp (fns.nsRepr W x)
  | .cell _ => runOp (fns.cellRepr W x)
  | _ => ret "?"
/-- `==` of the values of two dicts, for each key of the first one, up to the first that differ -/
def sameL (eq : V → V → M V) (r : List (V × V)) : List (V × V) → M Bool
  | [] => ret true
  | (k, v) :: l => match r.find? fun p => p.1 = k with
    | Option.none => ret false
    | some (_, w) => thn (if w = v then ret true else thn (eq v w) fun x => ret (x = .b true)) fun e => if e then sameL eq r l else ret false
def num : V → V | .b v => .i (if v then 1 else 0) | x => x
def noOrder (x y : V) (c : Cmp) (s : St) : X := ⟨"TypeError", s!"'{sym c}' not supported between instances of '{cut 100 (tpName x s)}' and '{cut 100 (tpName y s)}'"⟩
def cmpV (x y : V) (c : Cmp) : M V := match num x, num y with
  | .i a, .i b => ret (.b (ofOrd (compare a b) c))
  | .str a, .str b => ret (.b (ofOrd (compare a.toList b.toList) c))
  | .o k, .o j => thn (say s!"cmp o{k} {sym c} o{j}") fun _ => match (obj os k).eq with
    | .exc e => err e "cmp"
    | .val v => if c = .eq then ret (.b ((obj os k).group = (obj os j).group)) else ret v
  | .cell _, .cell _ => runOp (fns.cellRich W x y c)
  | .d _, .d _ => if c ≠ .eq ∧ c ≠ .ne then fun s => (.error (noOrder x y c s), s) else fun s =>
    let l := dictOf x s; let r := dictOf y s
    thn (if l.length = r.length then sameL (fun a b => W.richCmp a b .eq) r l else ret false) (fun e => ret (.b (if c = .eq then e else !e))) s
  | .ns _, .ns _ => if c = .eq ∨ c = .ne then runOp (fns.nsCompare W x y c) else fun s => (.error (noOrder x y c s), s)
  | a, b => match c with
    | .eq => ret (.b (a = b)) | .ne => ret (.b (a ≠ b))
    | c => fun s => (.error (noOrder x y c s), s)
/-- next(it) again and again, to the end -/
def drain (r : V) : Nat → M Unit
  | 0 => ret ()
  | n + 1 => thn (runOp (fns.revNext W r)) fun x => if x.isSome then drain r n else ret ()
def getItem (x : V) (i : Int) : M V := match x with
  | .o k => thn (say s!"item o{k} {i}") fun _ => fun s =>
    let first : M Unit := match (obj os k).re with
      | some (j, all) => if j = i ∧ k ∉ s.fired ∧ 0 < s.revs.size then fun s => (if all then drain W (.rev 0) 30 else thn (runOp (fns.revSet W (.rev 0) (.i 1))) fun _ => ret ()) { s with fired := k :: s.fired } else ret ()
      | _ => ret ()
    thn first (fun _ => match ((obj os k).items.getD [])[i.toNat]? with | some a => act a "item" | Option.none => err "IndexError" "item") s
  | .str t => fun s => match (seqOf (.str t) s)[i.toNat]? with | some v => (.ok v, s) | Option.none => (.error ⟨"IndexError", "string index out of range"⟩, s)
  | x => fun s => match (seqOf x s)[i.toNat]? with | some v => (.ok v, s) | Option.none => (.error ⟨"IndexError", "tuple index out of range"⟩, s)
def world : World V X St where
  notImpl := .ni
  none := .none
  ofBool := .b
  typeOf x s := .ty (tpName x s)
  tpName := tpName
  shortName x s := match x with | .ns n => if nsClass s n = "types.SimpleNamespace" then "SimpleNamespace" else nsClass s n | _ => ""
  fullName x s := pre (tpName x s)
  addr _ _ := "@"
  newTuple l s := (.t s.tups.size, { s with tups := s.tups.push l })
  int n s := (.i n, s)
  richCmp := cmpV os W
  repr := repr os W
  isCell x _ := match x with | .cell _ => true | _ => false
  cell x s := match x with | .cell n => s.cells.getD n Option.none | _ => Option.none
  putCell x v s := match x with | .cell n => { s with cells := s.cells.modify n fun _ => v } | _ => s
  special x := match x with
    | .o k => ret ((obj os k).back.map fun a => match a with | .val .none => .none | _ => .m k)
    | _ => ret Option.none
  callNo f := match f with
    | .m k => thn (say s!"reversed o{k}") fun _ => act ((obj os k).back.getD (.exc "?")) "reversed"
    | .ty t => if t = "NZ" then ret (.i 3) else if t = "NB" then err "Boom" "init" else fun s => (.ok (.ns s.nss.size), { s with nss := s.nss.push (t, .d s.dicts.size), dicts := s.dicts.push ([], false) })
    | _ => err "?" "call"
  isSeq x _ := match x with | .o k => (obj os k).items.isSome | .t _ | .str _ => true | _ => false
  size x := match x with
    | .o k => thn (say s!"len o{k}") fun _ => fun s => match s.lens.getD k Option.none with | some n => (.ok (n : Int), s) | Option.none => (.error ⟨"Boom", "len"⟩, s)
    | x => fun s => (.ok ((seqOf x s).length : Int), s)
  getItem := getItem os W
  asSsize x := match x with
    | .i n => if -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 then ret n else err "OverflowError" "Python int too large to convert to C ssize_t"
    | .b v => ret (if v then 1 else 0)
    | _ => err "TypeError" "an integer is required"
  matches_ e n := e.cls = n ∨ (n = "IndexError" ∧ e.cls = "SubIndex")
  rev x s := match x with | .rev n => (s.revs.getD n ("", ⟨-1, Option.none⟩)).2 | _ => ⟨-1, Option.none⟩
  newRev t r s := (.rev s.revs.size, { s with revs := s.revs.push (match t with | .ty n => n | _ => "", r) })
  putRev x r s := match x with | .rev n => { s with revs := s.revs.modify n fun p => (p.1, r) } | _ => s
  nsType := .ty "types.SimpleNamespace"
  isNs x _ := match x with | .ns _ => true | _ => false
  dict x s := match x with | .ns n => (s.nss.getD n ("", .none)).2 | _ => .none
  alloc t s := (.ns s.nss.size, { s with nss := s.nss.push (match t with | .ty n => n | _ => "", .none) })
  putDict x d s := match x with | .ns n => { s with nss := s.nss.modify n fun p => (p.1, d) } | _ => s
  newDict s := (.d s.dicts.size, { s with dicts := s.dicts.push ([], false) })
  exactDict x s := match x with | .d n => !(s.dicts.getD n ([], false)).2 | _ => false
  toDict x := match x with
    | .d _ => fun s => (.ok (.d s.dicts.size), { s with dicts := s.dicts.push (dictOf x s, false) })
    | .l n => fun s => (.ok (.d s.dicts.size), { s with dicts := s.dicts.push ((s.lists.getD n []).foldl (fun l p => put l p.1 p.2) [], false) })
    | .t n => fun s => if s.tups.getD n [] = [] then (.ok (.d s.dicts.size), { s with dicts := s.dicts.push ([], false) }) else (.error ⟨"?", "tuple"⟩, s)
    | x => fun s => (.error ⟨"TypeError", s!"'{cut 200 (tpName x s)}' object is not iterable"⟩, s)
  strKeys d s := (dictOf d s).all fun p => match p.1 with | .str _ => true | _ => false
  update d e s := (.ok (), match d with | .d n => { s with dicts := s.dicts.modify n fun p => ((dictOf e s).foldl (fun l p => put l p.1 p.2) p.1, p.2) } | _ => s)
  keys d s := (dictOf d s).map (·.1)
  get d k s := (.ok (look (dictOf d s) k), s)
  isStr x _ := match x with | .str _ => true | _ => false
  text x _ := match x with | .str t => t | _ => ""
  enter x s := if x ∈ s.active then (.ok true, s) else (.ok false, { s with active := x :: s.active })
  leave x s := { s with active := s.active.filter fun y => y ≠ x }
end
/-- The world with this many levels of objects in objects; the lowest one raises. -/
def level (os : Array Obj) : Nat → World V X St
  | 0 => { world os (dead os) with richCmp := fun _ _ _ => err "RecursionError" "", repr := fun _ => err "RecursionError" "", getItem := fun _ _ => err "RecursionError" "" }
  | n + 1 => world os (level os n)
where dead (_ : Array Obj) : World V X St :=
  { notImpl := .ni, none := .none, ofBool := .b, typeOf := fun _ _ => .none, tpName := tpName, shortName := tpName, fullName := tpName, addr := fun _ _ => "@", newTuple := fun _ s => (.none, s), int := fun n s => (.i n, s), richCmp := fun _ _ _ => err "RecursionError" "", repr := fun _ => err "RecursionError" "", isCell := fun _ _ => false, cell := fun _ _ => Option.none, putCell := fun _ _ s => s,
    special := fun _ => err "RecursionError" "", callNo := fun _ => err "RecursionError" "", isSeq := fun _ _ => false, size := fun _ => err "RecursionError" "", getItem := fun _ _ => err "RecursionError" "", asSsize := fun _ => err "RecursionError" "", matches_ := fun _ _ => false, rev := fun _ _ => ⟨-1, Option.none⟩, newRev := fun _ _ s => (.none, s), putRev := fun _ _ s => s, nsType := .none, isNs := fun _ _ => false, dict := fun _ _ => .none,
    alloc := fun _ s => (.none, s), putDict := fun _ _ s => s, newDict := fun s => (.none, s), exactDict := fun _ _ => false, toDict := fun _ => err "RecursionError" "", strKeys := fun _ _ => false, update := fun _ _ => err "RecursionError" "", keys := fun _ _ => [], get := fun _ _ => err "RecursionError" "", isStr := fun _ _ => false, text := fun _ _ => "", enter := fun _ => err "RecursionError" "", leave := fun _ s => s }
end PyLean.CoreLibs.Sml.Real
