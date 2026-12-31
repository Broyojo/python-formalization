import PyLean.CoreLibs.Gal.Proofs

/-!
The world of the difftest of Objects/genericaliasobject.c: builtin classes, TypeVar (T3 has the default int), TypeVarTuple, ParamSpec and Unpack[Ts] with what Lib/typing.py does for them, None, `...`, int, str, tuples and lists, subclasses of these with an `__iter__` that logs and goes backwards, functions, and objects that log each special method and attribute that is asked for, and can raise there.
What an alias in an alias does goes to the functions of the model again, in a world of one level less.
-/

namespace PyLean.CoreLibs.Gal.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Gal

inductive V | none | ell | ni | b (v : Bool) | i (n : Int) | str (s : String) | ty (n : String) | o (n : Nat) | fn (n : Nat) | tv (n : Nat) | tvt (n : Nat) | ps (n : Nat) | unp (n : Nat) | fr (s : String) | m (prep : Bool) (x : V) | t (id : Nat) | l (id : Nat) | a (id : Nat) | it (id : Nat) | bi (n : String)
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  deriving DecidableEq
/-- What an attribute or a call gives: an exception, the first argument, or this -/
inductive Act | boom | echo | val (v : V)
/-- One of the objects that log -/
structure Obj where
  attrs : List (String × Act)
  hash : Option Int
  group : Nat
  eqBad : Bool
  reprBad : Bool
  clears : Bool
  iter : Bool
  ret : Act
  /-- the class of the exception of setattr(), "" for none -/
  set : String
  dir : Option (List String)
structure St where
  tups : Array (List V × Bool) := #[]
  lists : Array (List V × Bool) := #[]
  als : Array (String × Ga V) := #[]
  its : Array (Option V) := #[]
  hashes : List (Nat × Int) := []
  log : Array String := #[]
  pool : Array V := #[]
  /-- the iterator that iter() gave last -/
  cur : V := .none
abbrev M (α : Type) := St → Except X α × St
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def err {α} (c m : String) : M α := fun s => (.error ⟨c, m⟩, s)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
instance : Monad M where
  pure := ret
  bind := thn
def look {α} (f : St → α) : M α := fun s => (.ok (f s), s)
def say (t : String) : M Unit := fun s => (.ok (), { s with log := s.log.push t })
def each {α β} (f : α → M β) : List α → M (List β) | [] => ret [] | x :: l => thn (f x) fun y => thn (each f l) fun r => ret (y :: r)
def tupOf (x : V) (s : St) : List V := match x with | .t n => (s.tups.getD n ([], false)).1 | .l n => (s.lists.getD n ([], false)).1 | _ => []
def isSub (x : V) (s : St) : Bool := match x with | .t n => (s.tups.getD n ([], false)).2 | .l n => (s.lists.getD n ([], false)).2 | _ => false
def mkTup (l : List V) (s : St) : V × St := (.t s.tups.size, { s with tups := s.tups.push (l, false) })
def mkList (l : List V) (s : St) : V × St := (.l s.lists.size, { s with lists := s.lists.push (l, false) })
def new (f : St → V × St) : M V := fun s => (.ok (f s).1, (f s).2)
def noGa : Ga V := ⟨.none, .none, Option.none, false, false⟩
def gaOf (x : V) (s : St) : Ga V := match x with | .a n => (s.als.getD n ("", noGa)).2 | _ => noGa
def runOp {α} (p : L X St α) : M α := fun s => match p.run 5000 s with
  | some (.ok a, s) => (.ok a, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new c m), s) => (.error ⟨c, m⟩, s) | Option.none => (.error ⟨"STEPS", ""⟩, s)
/-- tuple_hash() -/
def mixHash (l : List Int) : Int :=
  let p1 : UInt64 := 11400714785074694791; let p2 : UInt64 := 14029467366897019727; let p5 : UInt64 := 2870177450012600261
  let acc := l.foldl (fun acc h => let acc := acc + (UInt64.ofInt h) * p2; ((acc <<< 31) ||| (acc >>> 33)) * p1) p5
  let acc := acc + (UInt64.ofNat l.length ^^^ (p5 ^^^ 3527539))
  if acc = 18446744073709551615 then 1546275796 else (BitVec.ofNat 64 acc.toNat).toInt
def nameOf (x : V) (s : St) : String := match x with
  | .none => "NoneType" | .ell => "ellipsis" | .ni => "NotImplementedType" | .b _ => "bool" | .i _ => "int" | .str _ => "str" | .ty _ => "type" | .o _ => "m.O" | .fn _ => "function" | .tv _ => "typing.TypeVar" | .tvt _ => "typing.TypeVarTuple" | .ps _ => "typing.ParamSpec"
  | .unp _ => "typing._UnpackGenericAlias" | .fr _ => "annotationlib.ForwardRef" | .m _ _ => "builtin_function_or_method" | .t _ => if isSub x s then "m.TS" else "tuple" | .l _ => if isSub x s then "m.LS" else "list" | .a n => if (s.als.getD n ("", noGa)).1 = "GS" then "m.GS" else "types.GenericAlias" | .it _ => "generic_alias_iterator" | .bi _ => "builtin_function_or_method"
/-- The items by iteration -/
def walk (x : V) : M (List V) := fun s => if isSub x s then thn (say "iter") (fun _ => ret (tupOf x s).reverse) s else (.ok (tupOf x s), s)
def own : List String := ["__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__"]

section
variable (os : Array Obj) (W : World V X St)
def obj (n : Nat) : Obj := os.getD n ⟨[], some 0, 0, false, false, false, false, .boom, "", Option.none⟩
/-- The items of a list from number i on, each read when its turn comes -/
def live {β} (f : V → M β) (x : V) : Nat → Nat → M (List β)
  | 0, _ => ret []
  | n + 1, i => fun s => match (tupOf x s)[i]? with | Option.none => (.ok [], s) | some y => thn (f y) (fun r => thn (live f x n (i + 1)) fun l => ret (r :: l)) s
def quote (s : String) : String := s!"'{s}'"
/-- repr(); at has the lists that are being written. -/
def reprV : Nat → List Nat → V → M String
  | 0, _, _ => err "STEPS" "repr"
  | n + 1, at_, x => match x with
    | .none => ret "None" | .ell => ret "Ellipsis" | .ni => ret "NotImplemented" | .b v => ret (if v then "True" else "False") | .i v => ret (toString v) | .str s => ret (quote s)
    | .ty "GenericAlias" => ret "<class 'types.GenericAlias'>" | .ty "KP" => ret "<class 'm.KP'>" | .ty v => ret s!"<class '{v}'>"
    | .o k => thn (say s!"repr o{k}") fun _ => fun s =>
      let s := if (obj os k).clears then { s with lists := s.lists.modify 0 fun p => ([], p.2) } else s
      if (obj os k).reprBad then (.error ⟨"Boom", "repr"⟩, s) else (.ok s!"<O{k}>", s)
    | .fn k => ret s!"<function F{k}>" | .tv k => ret s!"~T{k}" | .tvt k => ret s!"~Ts{k}" | .ps k => ret s!"~P{k}" | .unp k => ret s!"typing.Unpack[~Ts{k}]" | .fr s => ret s!"ForwardRef({quote s})"
    | .t _ => fun s => thn (each (reprV n at_) (tupOf x s)) (fun l => ret (match l with | [y] => s!"({y},)" | l => "(" ++ ", ".intercalate l ++ ")")) s
    | .l k => if k ∈ at_ then ret "[...]" else (thn (live (reprV n (k :: at_)) x 40 0) fun l => ret ("[" ++ ", ".intercalate l ++ "]"))
    | .a _ => runOp (fns.repr W x)
    | _ => ret "?"
def repr (x : V) : M String := reprV os W 40 [] x
def isStrV : V → Bool | .str _ => true | _ => false
/-- An attribute; none for AttributeError -/
def attr (x : V) (name : String) : M (Option V) := match x with
  -- KP is a class that has the names of a type variable; an alias of it hands them on
  | .ty "KP" => match name with
    | "__qualname__" => ret (some (.str "KP")) | "__module__" => ret (some (.str "m"))
    | "__typing_subst__" => ret (some (.bi "five")) | "__typing_is_unpacked_typevartuple__" => ret (some (.b true))
    | "__parameters__" => thn (new (mkTup [.tv 0])) fun t => ret (some t)
    | _ => ret Option.none
  | .ty n => ret (match name with | "__qualname__" => some (.str n) | "__module__" => some (.str (match n with | "GenericAlias" => "types" | _ => "builtins")) | _ => Option.none)
  | .fn n => ret (match name with | "__qualname__" => some (.str s!"F{n}") | "__module__" => some (.str "m") | _ => Option.none)
  | .o n => thn (say s!"get o{n} {name}") fun _ => match (obj os n).attrs.lookup name with | some (.val v) => ret (some v) | some _ => err "Boom" "attr" | Option.none => ret Option.none
  | .tv _ | .tvt _ | .ps _ => ret (match name with | "__typing_subst__" => some (.m false x) | "__typing_prepare_subst__" => some (.m true x) | _ => Option.none)
  | .unp n => match name with
    | "__parameters__" | "__args__" => thn (new (mkTup [.tvt n])) fun t => ret (some t)
    | "__typing_is_unpacked_typevartuple__" => ret (some (.b true))
    | "__typing_unpacked_tuple_args__" => ret (some .none)
    | "__qualname__" => ret (some (.str "Unpack")) | "__module__" => ret (some (.str "typing"))
    | "__origin__" => ret (some (.ty "Unpack"))
    | _ => ret Option.none
  | .a _ => fun s =>
    if name = "__parameters__" then thn (runOp (fns.parameters W x)) (fun v => ret (some v)) s
    else if name = "__typing_unpacked_tuple_args__" then thn (runOp (fns.tupleArgs W x)) (fun v => ret (some v)) s
    else if name = "__origin__" then (.ok (some (gaOf x s).origin), s)
    else if name = "__args__" then (.ok (some (gaOf x s).args), s)
    else if name = "__unpacked__" then (.ok (some (.b (gaOf x s).starred)), s)
    else if name ∈ attrBlocked then (.ok Option.none, s)
    else W.getOpt (gaOf x s).origin name s
  | _ => ret Option.none
def strOf (x : V) : M String := match x with | .str s => ret s | x => repr os W x

/-! Lib/typing.py -/
def typeCheck (msg : String) (x : V) : M V := match x with
  | .none => ret (.ty "NoneType")
  | .str s => ret (.fr s)
  | .t _ => fun s => if isSub x s then (.ok x, s) else thn (repr os W x) (fun r => err "TypeError" s!"{msg} Got {String.ofList (r.toList.take 100)}.") s
  | x => ret x
def tvSubst (x : V) : M V := thn (typeCheck os W "Parameters to generic types must be types." x) fun x => fun s =>
  let bad := match x with | .unp _ => true | .a _ => (gaOf x s).starred | _ => false
  if bad then thn (repr os W x) (fun r => err "TypeError" s!"{r} is not valid as type argument") s else (.ok x, s)
def psSubst (x : V) : M V := match x with
  | .l _ | .t _ => thn (walk x) fun l => thn (each (typeCheck os W "Expected a type.") l) fun l => new (mkTup l)
  | .ell | .ps _ => ret x
  | x => thn (strOf os W x) fun r => err "TypeError" s!"Expected a list of types, an ellipsis, ParamSpec, or Concatenate. Got {r}"
def paramsOf (al : V) : M (List V) := thn (attr os W al "__parameters__") fun p => look fun s => tupOf (p.getD .none) s
def tvPrep (me al args : V) : M V := thn (paramsOf os W al) fun ps => fun s =>
  let i := ps.idxOf me; let n := (tupOf args s).length
  if me ∉ ps then (.error ⟨"ValueError", "sequence.index(x): x not in sequence"⟩, s)
  else if i < n then (.ok args, s) else if i = n ∧ me = .tv 3 then new (mkTup (tupOf args s ++ [.ty "int"])) s
  else thn (strOf os W al) (fun r => err "TypeError" s!"Too few arguments for {r}; actual {n}, expected at least {i + 1}") s
/-- The place and the class of the one argument `*tuple[x, ...]` -/
def fillOf : List V → Nat → Option (Nat × V) → M (Option (Nat × V))
  | [], _, r => ret r
  | x :: l, k, r => if (match x with | .ty _ => true | _ => false) then fillOf l (k + 1) r else thn (attr os W x "__typing_unpacked_tuple_args__") fun u => fun s =>
      let q := tupOf (u.getD .none) s
      if q.length = 2 ∧ q.getLast? = some .ell then (if r.isSome then err "TypeError" "More than one unpacked arbitrary-length tuple argument" s else fillOf l (k + 1) (some (k, q.headD .none)) s)
      else fillOf l (k + 1) r s
def tvtPrep (me al args : V) : M V := thn (paramsOf os W al) fun ps => fun s =>
  let i := ps.idxOf me; let as := tupOf args s
  if me ∉ ps then (.error ⟨"ValueError", "tuple.index(x): x not in tuple"⟩, s)
  else if (ps.drop (i + 1)).any (fun p => match p with | .tvt _ => true | _ => false) then thn (strOf os W al) (fun r => err "TypeError" s!"More than one TypeVarTuple parameter in {r}") s
  else thn (fillOf os W as 0 Option.none) (fun v =>
    let alen := as.length; let plen := ps.length
    let left := match v with | some (k, _) => min i k | _ => i
    let right := match v with | some (k, _) => min (plen - i - 1) (alen - k - 1) | _ => plen - i - 1
    let f := match v with | some (_, x) => x | _ => .none
    if v.isNone ∧ left + right > alen then thn (strOf os W al) fun r => err "TypeError" s!"Too few arguments for {r}; actual {alen}, expected at least {plen - 1}"
    else thn (new (mkTup ((as.take (alen - right)).drop left))) fun rep => new (mkTup (as.take left ++ List.replicate (i - left) f ++ [rep] ++ List.replicate (plen - right - left - i - 1) f ++ as.drop (alen - right)))) s
def isParamExpr : V → Bool | .ell | .t _ | .l _ | .ps _ => true | _ => false
def psPrep (me al args : V) : M V := thn (paramsOf os W al) fun ps => fun s =>
  let i := ps.idxOf me; let as := tupOf args s
  if me ∉ ps then (.error ⟨"ValueError", "tuple.index(x): x not in tuple"⟩, s)
  else if i ≥ as.length then thn (strOf os W al) (fun r => err "TypeError" s!"Too few arguments for {r}") s
  else if ps.length = 1 ∧ isParamExpr (as.headD .none) = false then new (mkTup [args]) s
  else match as.getD i .none with
    | .l n => thn (walk (.l n)) (fun l => thn (new (mkTup l)) fun t => new (mkTup (as.take i ++ [t] ++ as.drop (i + 1)))) s
    | _ => (.ok args, s)

/-- What the log shows of an object, down to this depth -/
def shown (s : St) : Nat → V → String
  | 0, _ => ".."
  | n + 1, x =>
    let l := " ".intercalate ((tupOf x s).map (shown s n))
    match x with
    | .none => "None" | .ell => "..." | .ni => "NI" | .b v => if v then "True" else "False" | .i v => toString v | .str t => s!"s{t}" | .ty v => v | .o k => s!"o{k}" | .fn k => s!"f{k}" | .tv k => s!"T{k}" | .tvt k => s!"Ts{k}" | .ps k => s!"P{k}" | .unp k => s!"U{k}" | .fr t => s!"R{t}" | .m _ _ => "method"
    | .t _ => (if isSub x s then "S" else "") ++ "(" ++ l ++ ")" | .l _ => (if isSub x s then "S" else "") ++ "[" ++ l ++ "]"
    | .a k => let g := s.als.getD k ("", noGa); (if g.1 = "GS" then "G" else "A") ++ (if g.2.starred then "*" else "") ++ shown s n g.2.origin ++ "[" ++ " ".intercalate ((tupOf g.2.args s).map (shown s n)) ++ "]"
    | .it _ => "iterator" | .bi t => t
def act (a : Act) (args : List V) : M V := match a with | .boom => err "Boom" "call" | .echo => ret (args.headD .none) | .val v => ret v
/-- A call with these arguments, the last of which have these names -/
def callV (x : V) (args : List V) (names : List String) : M V := match x with
  | .o _ | .fn _ => fun s =>
    let k := args.length - names.length
    let t := (args.take k).map (shown s 5) ++ (names.zip (args.drop k)).map fun (n, v) => s!"{n}={shown s 5 v}"
    thn (say s!"call {shown s 1 x} ({" ".intercalate t})") (fun _ => act (obj os (match x with | .o n | .fn n => n | _ => 0)).ret args) s
  | .m false (.tv _) => tvSubst os W (args.headD .none)
  | .m false (.ps _) => psSubst os W (args.headD .none)
  | .m false _ => err "TypeError" "Substitution of bare TypeVarTuple is not supported"
  | .m true (.tv n) => tvPrep os W (.tv n) (args.headD .none) (args.getD 1 .none)
  | .m true (.tvt n) => tvtPrep os W (.tvt n) (args.headD .none) (args.getD 1 .none)
  | .m true (.ps n) => psPrep os W (.ps n) (args.headD .none) (args.getD 1 .none)
  | .bi "five" => ret (.i 5)
  | .ty "int" => ret (.i 0) | .ty "str" => ret (.str "") | .ty "tuple" => new (mkTup []) | .ty "list" => new (mkList [])
  | .a _ => thn (new (mkTup (names.map .str))) fun ns => fun s => runOp (fns.vectorcall W x args (args.length - names.length) (if names.isEmpty then Option.none else some ns)) s
  | x => fun s => (.error ⟨"TypeError", s!"'{nameOf x s}' object is not callable"⟩, s)
def hashV : Nat → V → M Int
  | 0, _ => err "STEPS" "hash"
  | n + 1, x => match x with
    | .i v => let r := (if v < 0 then -1 else 1) * ((v.natAbs % 2305843009213693951 : Nat) : Int); ret (if r = -1 then -2 else r)
    | .o k => thn (say s!"hash o{k}") fun _ => match (obj os k).hash with | some h => ret h | Option.none => err "Boom" "hash"
    | .t k => fun s => match s.hashes.lookup k with
      | some h => (.ok h, s)
      | Option.none => thn (each (hashV n) (tupOf x s)) (fun l => fun s => (.ok (mixHash l), { s with hashes := (k, mixHash l) :: s.hashes })) s
    | .l _ => fun s => (.error ⟨"TypeError", s!"unhashable type: '{if isSub x s then "LS" else "list"}'"⟩, s)
    | .a _ => runOp (fns.hash W x)
    -- the address of the object, about which nothing is known: one number for all of them; the difftest does not ask for it
    | .ty _ | .tv _ | .fn _ => ret 1000
    | _ => err "?" "hash"
def sub? (x : V) (s : St) : Bool := match x with | .a n => (s.als.getD n ("", noGa)).1 = "GS" | .o n => (obj os n).iter | x => isSub x s
def kin : V → V → Bool | .a _, .a _ | .t _, .t _ | .l _, .l _ | .o _, .o _ => true | _, _ => false
/-- The items of two tuples in turn, up to the first two that are not equal -/
def eqL (f : V → V → M Bool) : List V → List V → M Bool
  | [], [] => ret true
  | p :: l, q :: r => thn (if p = q then ret true else f p q) fun e => if e then eqL f l r else ret false
  | _, _ => ret false
/-- `==` as truth; for one object with itself this is not asked. -/
def eqV : Nat → V → V → M Bool
  | 0, _, _ => err "STEPS" "eq"
  | n + 1, x, y => fun s =>
    let (x, y) := if sub? os x s = false ∧ sub? os y s = true ∧ kin x y = true then (y, x) else (x, y)
    let go := eqL (eqV n)
    match x, y with
    | .o k, .o j => thn (say s!"eq o{k} o{j}") (fun _ => if (obj os k).eqBad then err "Boom" "eq" else ret ((obj os k).group = (obj os j).group)) s
    | .t _, .t _ => go (tupOf x s) (tupOf y s) s
    | .l _, .l _ => if (tupOf x s).length ≠ (tupOf y s).length then (.ok false, s) else go (tupOf x s) (tupOf y s) s
    | .a _, .a _ => thn (runOp (fns.compare W x y .eq)) (fun r => ret (r = .b true)) s
    | x, y => (.ok (x = y), s)
def isAl : V → Bool | .a _ => true | _ => false
def attrM (x name : V) : M V := match name with
  | .str n => fun s => if isAl x = true ∧ n ∉ attrBlocked ∧ n ∉ attrExceptions then W.getAttr (gaOf x s).origin name s else (thn (attr os W x n) fun r => match r with
    | some v => ret v
    | Option.none => fun s => (.error ⟨"AttributeError", match x with | .o _ | .unp _ => n | .a _ => s!"'{if sub? os x s then "GS" else "types.GenericAlias"}' object has no attribute '{n}'" | .ty t => s!"type object '{t}' has no attribute '{n}'" | x => s!"'{((nameOf x s).dropPrefix "m.").toString}' object has no attribute '{n}'"⟩, s)) s
  | n => fun s => (.error ⟨"TypeError", s!"attribute name must be string, not '{nameOf n s}'"⟩, s)
/-- `bare`: the builtins of the frame are empty. -/
def world (bare : Bool) : World V X St where
  isType x _ := match x with | .ty _ => true | _ => false
  isTuple x _ := match x with | .t _ => true | _ => false
  isList x _ := match x with | .l _ => true | _ => false
  exactList x s := match x with | .l _ => !isSub x s | _ => false
  isStr x _ := isStrV x
  isAlias x _ := match x with | .a _ => true | _ => false
  hasIter x _ := match x with | .tvt _ | .t _ | .l _ | .a _ | .str _ | .unp _ => true | .o n => (obj os n).iter | _ => false
  hasVector x s := match x with | .ty n => n ∈ ["int", "str", "tuple", "list"] | .fn _ | .bi _ | .m _ _ => true | .a _ => (gaOf x s).vector | _ => false
  none := .none
  noneType := .ty "NoneType"
  ellipsis := .ell
  notImpl := .ni
  tupleType := .ty "tuple"
  aliasType := .ty "GenericAlias"
  ofBool := .b
  text x _ := match x with | .str t => t | _ => ""
  items := tupOf
  typeOf x s := match x with | .a n => .ty (s.als.getD n ("", noGa)).1 | _ => .none
  newTuple := mkTup
  newList := mkList
  str t s := (.str t, s)
  alias := gaOf
  newAlias t g s := (.a s.als.size, { s with als := s.als.push (match t with | .ty n => n | _ => "", g) })
  putParams x p s := match x with | .a n => { s with als := s.als.modify n fun q => (q.1, { q.2 with params := some p }) } | _ => s
  iter x s := match x with | .it n => (s.its.getD n Option.none) | _ => Option.none
  newIter x s := (.it s.its.size, { s with its := s.its.push (some x) })
  putIter x v s := match x with | .it n => { s with its := s.its.modify n fun _ => v } | _ => s
  enter d := if d < 60 then ret () else err "RecursionError" "deep"
  hasAttr x n := thn (attr os W x n) fun r => ret r.isSome
  getOpt := attr os W
  getAttr := attrM os W
  generic := attrM os W
  setAttr x n v := match x with
    | .o k => fun s => thn (say s!"set o{k} {n} {shown s 5 v}") (fun _ => if (obj os k).set = "" then ret () else err (obj os k).set "set") s
    | .fn _ => ret ()
    | _ => err "AttributeError" ""
  matches_ e n := e.cls = n ∨ (n = "AttributeError" ∧ e.cls = "MyAttr")
  repr := repr os W
  strOf := strOf os W
  tname := nameOf
  isTrue x s := (.ok (match x with | .none => false | .b v => v | .i v => v ≠ 0 | .str t => t ≠ "" | .t _ | .l _ => (tupOf x s).length ≠ 0 | _ => true), s)
  seq := walk
  call f l := callV os W f l []
  callKw f a k := fun s => match k with
    | some (.l n) => let q := (s.lists.getD n ([], false)).1; let names := (q.take (q.length / 2)).map fun v => match v with | .str t => t | _ => "?"; callV os W f (tupOf a s ++ q.drop (q.length / 2)) names s
    | _ => callV os W f (tupOf a s) [] s
  callVec f l _ k := fun s => callV os W f l (((k.map (tupOf · s)).getD []).map fun v => match v with | .str t => t | _ => "?") s
  getItem x t := match x with
    | .a _ => runOp (fns.getitem W x t)
    | .unp _ => ret t
    | .o k => fun s => thn (say s!"item o{k} {shown s 5 t}") (fun _ => act (obj os k).ret [t]) s
    | x => fun s => (.error ⟨"TypeError", s!"'{nameOf x s}' object is not subscriptable"⟩, s)
  hash := hashV os W 40
  eq := eqV os W 40
  richEq x y := thn (eqV os W 40 x y) fun r => ret (.b r)
  dir x := match x with
    | .o k => thn (say s!"dir o{k}") fun _ => match (obj os k).dir with | some l => new (mkList (l.map .str)) | Option.none => err "Boom" "dir"
    | _ => err "?" "dir"
  contains d e s := (.ok (e ∈ tupOf d s), s)
  append d e s := match d with | .l n => { s with lists := s.lists.modify n fun p => (p.1 ++ [e], p.2) } | _ => s
  builtin n := if bare then err "AttributeError" n else ret (.bi n)
  clearWeak _ s := s
  drop _ s := s
  free _ s := s
end
/-- The world with this many levels of aliases in aliases; below them each step raises. -/
def level (os : Array Obj) (bare : Bool) : Nat → World V X St
  | 0 => { isType := fun _ _ => true, isTuple := fun _ _ => false, isList := fun _ _ => false, exactList := fun _ _ => false, isStr := fun _ _ => false, isAlias := fun _ _ => false, hasIter := fun _ _ => false, hasVector := fun _ _ => false, none := .none, noneType := .none, ellipsis := .none, notImpl := .none, tupleType := .none, aliasType := .none, ofBool := .b,
           text := fun _ _ => "", items := tupOf, typeOf := fun _ _ => .none, newTuple := mkTup, newList := mkList, str := fun _ s => (.none, s), alias := gaOf, newAlias := fun _ _ s => (.none, s), putParams := fun _ _ s => s, iter := fun _ _ => Option.none, newIter := fun _ s => (.none, s), putIter := fun _ _ s => s,
           enter := fun _ => err "DEEP" "", hasAttr := fun _ _ => err "DEEP" "", getOpt := fun _ _ => err "DEEP" "", getAttr := fun _ _ => err "DEEP" "", generic := fun _ _ => err "DEEP" "", setAttr := fun _ _ _ => err "DEEP" "", matches_ := fun _ _ => false, repr := fun _ => err "DEEP" "", strOf := fun _ => err "DEEP" "", tname := nameOf, isTrue := fun _ => err "DEEP" "", seq := fun _ => err "DEEP" "",
           call := fun _ _ => err "DEEP" "", callKw := fun _ _ _ => err "DEEP" "", callVec := fun _ _ _ _ => err "DEEP" "", getItem := fun _ _ => err "DEEP" "", hash := fun _ => err "DEEP" "", eq := fun _ _ => err "DEEP" "", richEq := fun _ _ => err "DEEP" "", dir := fun _ => err "DEEP" "", contains := fun _ _ => err "DEEP" "", append := fun _ _ s => s, builtin := fun _ => err "DEEP" "", clearWeak := fun _ s => s, drop := fun _ s => s, free := fun _ s => s }
  | n + 1 => world os (level os bare n) bare
end PyLean.CoreLibs.Gal.Real
