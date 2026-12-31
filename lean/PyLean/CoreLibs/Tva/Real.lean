import PyLean.CoreLibs.Tva.Proofs

/-!
The world of the difftest of the type variables: TypeVar, ParamSpec and TypeVarTuple with evaluators that log each call, can raise, give another answer the next time, and read the attribute that is being computed; objects that log their special methods and can raise there; and the module typing, with stand-ins that log their calls, or as it is, or missing, or without its functions.
-/

namespace PyLean.CoreLibs.Tva.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tva

/-- `sub` is an instance of a subclass of str, `f` an evaluator, `o` an object of the test, `big` an object whose class has a long name, `x` a TypeVar, `p` a ParamSpec or a TypeVarTuple, `at` a ParamSpecArgs or ParamSpecKwargs, `c` a constant evaluator, `t` a tuple, `fr` a ForwardRef, `unp` typing.Unpack[...], `it` an iterator of a tuple, `u` a union of two, `al` a type alias, `ga` a generic alias, `k` a class that has Generic among its bases. -/
inductive V | none | ni | nd | b (v : Bool) | i (n : Int) | str (s : String) | sub (s : String) | ty (n : String) | f (n : Nat) | o (n : Nat) | big | x (n : Nat) | p (n : Nat) | at (n : Nat) | c (n : Nat) | t (n : Nat) | typing | fn (s : String) | fr (s : String) | unp (v : V) | it (v : V) | u (a b : V) | al (n : Nat) | ga (o a : V) | generic | k
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  deriving DecidableEq
inductive Act | exc (c : String) | val (v : V)
  deriving Inhabited
/-- The answers of an object: `__repr__`, `__str__` (none for a text), `__bool__`, `__index__`, `__len__`, `__eq__`, `__parameters__` -/
structure Obj where
  repr : Option String := .none
  str : Option String := .none
  bool : Act := .val (.b true)
  index : Act := .val (.i 1)
  len : Act := .val (.i 1)
  eq : Act := .val (.b true)
  params : Act := .exc "Boom"
  deriving Inhabited
/-- An evaluator: what it gives at each call, the last answer again and again, and the attribute that its first call reads -/
structure Ev where
  acts : List Act
  re : Option String
  deriving Inhabited
structure Case where
  objs : Array Obj := #[]
  evs : Array Ev := #[]
  /-- typing: 0 stand-ins that log, 1 it cannot be imported, 2 its functions are missing, 3 as it is -/
  how : Nat := 3
  /-- what each stand-in gives -/
  fns : List (String × Act) := []
  /-- the module of the function that calls -/
  module : Option V := some (.str "m")
structure St where
  tvs : Array (Tv V) := #[]
  pss : Array (V × Ps V) := #[]
  ats : Array (V × V) := #[]
  cs : Array V := #[]
  als : Array (Al V) := #[]
  tups : Array (List V) := #[]
  mods : List (V × V) := []
  calls : List Nat := []
  owners : List (Nat × V) := []
  log : Array String := #[]
abbrev M (α : Type) := St → Except X α × St
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def err {α} (c m : String) : M α := fun s => (.error ⟨c, m⟩, s)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def say (t : String) : M Unit := fun s => (.ok (), { s with log := s.log.push t })
def act (a : Act) (w : String) : M V := match a with | .exc c => err c w | .val v => ret v
def tup0 : Tv V := ⟨.none, .none, .none, .none, .none, .none, .none, false, false, false⟩
def ps0 : V × Ps V := (.none, ⟨.none, .none, .none, .none, false, false, false⟩)
def tvOf (x : V) (s : St) : Tv V := match x with | .x n => s.tvs.getD n tup0 | _ => tup0
def psOf (x : V) (s : St) : V × Ps V := match x with | .p n => s.pss.getD n ps0 | _ => ps0
def atOf (x : V) (s : St) : V × V := match x with | .at n => s.ats.getD n (.none, .none) | _ => (.none, .none)
def constOf (x : V) (s : St) : V := match x with | .c n => s.cs.getD n .none | _ => .none
def al0 : Al V := ⟨.none, .none, .none, .none, .none, .none⟩
def alOf (x : V) (s : St) : Al V := match x with | .al n => s.als.getD n al0 | _ => al0
/-- `t 0` is the one empty tuple. -/
def itemsOf (x : V) (s : St) : List V := match x with | .t (n + 1) => s.tups.getD n [] | _ => []
def newTup (l : List V) (s : St) : V × St := if l = [] then (.t 0, s) else (.t (s.tups.size + 1), { s with tups := s.tups.push l })
def longName : String := "B" ++ String.ofList (List.replicate 40 'é')
def tpName (x : V) (s : St) : String := match x with
  | .none => "NoneType" | .ni => "NotImplementedType" | .nd => "NoDefaultType" | .b _ => "bool" | .i _ => "int" | .str _ => "str" | .sub _ => "SS" | .ty _ => "type" | .f _ => "function" | .o _ => "O" | .big => longName | .x _ => "typing.TypeVar"
  | .p _ => (match (psOf x s).1 with | .ty n => n | _ => "") | .at _ => (match (atOf x s).1 with | .ty n => n | _ => "") | .c _ => "_typing._ConstEvaluator" | .t _ => "tuple" | .typing => "module" | .fn _ => "function" | .fr _ => "annotationlib.ForwardRef" | .unp _ => "typing._UnpackGenericAlias" | .it _ => "tuple_iterator" | .u _ _ => "typing.Union" | .al _ => "typing.TypeAliasType" | .ga _ _ => "types.GenericAlias" | .generic => "type" | .k => "type"
/-- The class, up to those that no function of the file looks for -/
def typeOf (x : V) (s : St) : V := match x with | .p _ => (psOf x s).1 | .at _ => (atOf x s).1 | x => .ty (tpName x s)
def textOf : V → String | .str t => t | .sub t => t | _ => ""
def quote (s : String) : String := s!"'{s}'"
def commaSep (l : List String) : String := ", ".intercalate l

/-- What the log and the results show; the objects with a number are shown by it, the others by their contents. -/
def show' : Nat → St → V → String
  | 0, _, _ => "..."
  | k + 1, s, x => match x with
    | .none => "None" | .ni => "NI" | .nd => "ND" | .b v => if v then "True" else "False" | .i n => toString n | .str t => quote t | .sub t => s!"sub({t})" | .ty n => n | .f n => s!"f{n}" | .o n => s!"o{n}" | .big => "big" | .x n => s!"T{n}" | .p n => s!"P{n}"
    | .at _ => s!"{(match (atOf x s).1 with | .ty n => n | _ => "")}({show' k s (atOf x s).2})" | .c _ => s!"const({show' k s (constOf x s)})" | .t _ => "(" ++ commaSep ((itemsOf x s).map (show' k s)) ++ ")"
    | .typing => "typing" | .fn n => n | .fr t => s!"FR({t})" | .unp v => s!"Unpack[{show' k s v}]" | .it v => s!"iter{show' k s v}" | .u a b => s!"U[{show' k s a}, {show' k s b}]" | .al n => s!"A{n}" | .ga o a => s!"{show' k s o}[{show' k s a}]" | .generic => "Generic" | .k => "K"

section
variable (C : Case) (W : World V X St)
def obj (n : Nat) : Obj := C.objs.getD n {}
def runOp {α} (p : L X St α) : M α := fun s => match p.run 1000 s with
  | some (.ok a, s) => (.ok a, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new c m), s) => (.error ⟨c, m⟩, s) | Option.none => (.error ⟨"STEPS", ""⟩, s)
def runText (p : L X St V) : M String := thn (runOp p) fun v s => (.ok (textOf v), s)
def each {α} (f : V → M α) : List V → M (List α)
  | [] => ret []
  | x :: l => thn (f x) fun a => thn (each f l) fun r => ret (a :: r)
def repr : Nat → V → M String
  | 0, _ => ret "..."
  | k + 1, x => match x with
    | .none => ret "None" | .nd => runText (noDefaultRepr_ W x) | .ni => ret "NotImplemented" | .b v => ret (if v then "True" else "False") | .i n => ret (toString n) | .str t => ret (quote t) | .sub t => ret (quote t) | .ty n => ret s!"<class '{n}'>"
    | .o n => thn (say s!"repr o{n}") fun _ => match (obj C n).repr with | some c => err c "repr" | Option.none => ret s!"<O{n}>"
    | .big => ret "<big>" | .x _ => runText (typevarRepr_ W x)
    | .p _ => fun s => (if (psOf x s).1 = .ty "typing.ParamSpec" then runText (paramspecRepr_ W x) else runText (tvtRepr_ W x)) s
    | .at _ => fun s => (if (atOf x s).1 = .ty "typing.ParamSpecArgs" then runText (argsRepr_ W x) else runText (kwargsRepr_ W x)) s
    | .c _ => runText (constRepr_ W x)
    | .t _ => fun s => thn (each (repr k) (itemsOf x s)) (fun l => ret (match l with | [a] => s!"({a},)" | l => "(" ++ commaSep l ++ ")")) s
    | .fr t => ret s!"ForwardRef('{t}')" | .fn n => ret n | .f n => ret s!"f{n}" | .typing => ret "typing" | .unp v => thn (repr k v) fun t => ret s!"typing.Unpack[{t}]" | .it _ => ret "it" | .u _ _ => ret "u" | .al _ => fun s => (.ok (textOf (alOf x s).qualname), s) | .ga _ _ => ret "ga" | .generic => ret "<class 'typing.Generic'>" | .k => ret "<class 'K'>"
def strOf (x : V) : M String := match x with
  | .o n => thn (say s!"str o{n}") fun _ => match (obj C n).str with | some c => err c "str" | Option.none => ret s!"<S{n}>"
  | .str t => ret t | .sub t => ret t
  | x => repr C W 6 x
def typeRepr (x : V) : M String := match x with | .ty "NoneType" => ret "None" | .ty n => ret n | x => repr C W 6 x
/-- typing._type_check(x, msg), without the special forms of typing -/
def typeCheck (x : V) (msg : String) : M V := match x with
  | .none => ret (.ty "NoneType") | .str t => ret (.fr t) | .sub t => ret (.fr t)
  | .t _ => thn (repr C W 6 x) fun t => err "TypeError" s!"{msg} Got {String.ofList (t.toList.take 100)}."
  | x => ret x
def imp (n : String) : M V := if C.how = 1 then err "ModuleNotFoundError" s!"import of {n} halted; None in sys.modules" else ret .typing
def attrOf (x : V) (n : String) : M V := match x with
  | .typing => if C.how = 2 then err "AttributeError" s!"module 'typing' has no attribute '{n}'" else ret (.fn n)
  | .o k => if n = "__parameters__" then thn (say s!"get o{k} {n}") fun _ => act (obj C k).params "params" else err "AttributeError" s!"'O' object has no attribute '{n}'"
  | x => fun s => err "AttributeError" s!"'{tpName x s}' object has no attribute '{n}'" s
def callFn (f : V) (args : List V) : M V := match f with
  | .fn n => if C.how = 3 then (match n, args with
      | "_type_check", [x, .str m] => typeCheck C W x m
      | "_typevar_subst", [_, x] => typeCheck C W x "Parameters to generic types must be types."
      | _, _ => err "?" n)
    else thn (fun s => say s!"{n}({commaSep (args.map (show' 6 s))})" s) fun _ => match n, args with
      | "_type_check", [x, .str m] => (match C.fns.lookup n with | some (.exc c) => err c n | _ => typeCheck C W x m)
      | _, _ => act ((C.fns.lookup n).getD (.val .none)) n
  | _ => err "?" "call"
def getItem (x k : V) : M V := match x with
  | .fn n => if C.how = 3 then ret (.unp k) else thn (fun s => say s!"{n}[{show' 6 s k}]" s) fun _ => act ((C.fns.lookup n).getD (.val .none)) n
  | _ => err "?" "item"
/-- The getter of this name -/
def getter (x : V) (n : String) : M V := match x with
  | .x _ => (match n with | "__bound__" => runOp (typevarBound_ W x) | "__constraints__" => runOp (typevarConstraints_ W x) | "__default__" => runOp (typevarDefault_ W x) | _ => err "?" n)
  | .p _ => fun s => (if (psOf x s).1 = .ty "typing.ParamSpec" then runOp (paramspecDefault_ W x) else runOp (tvtDefault_ W x)) s
  | _ => err "?" n
def callEv (get : V → String → M V) (e : V) : M V := match e with
  | .f n => fun s =>
    let k := s.calls.count n
    let v := C.evs.getD n ⟨[.val .none], .none⟩
    thn (say s!"call f{n}") (fun _ => fun s =>
      let s := { s with calls := n :: s.calls }
      (match v.re, k with
        | some a, 0 => thn (get ((s.owners.lookup n).getD .none) a) fun _ => act (v.acts.getD k (v.acts.getLastD (.val .none))) "ev"
        | _, _ => act (v.acts.getD k (v.acts.getLastD (.val .none))) "ev") s) s
  | _ => err "?" "ev"
def isTrue (x : V) : M Bool := match x with
  | .none => ret false | .b v => ret v | .i n => ret (n ≠ 0) | .str t => ret (t ≠ "") | .sub t => ret (t ≠ "") | .t _ => fun s => (.ok (itemsOf x s ≠ []), s)
  | .o n => thn (say s!"bool o{n}") fun _ => thn (act (obj C n).bool "bool") fun v => ret (v = .b true)
  | _ => ret true
def index (x : V) : M Int := match x with
  | .i n => ret n | .b v => ret (if v then 1 else 0)
  | .o n => thn (say s!"index o{n}") fun _ => thn (act (obj C n).index "index") fun v => match v with | .i k => ret k | _ => err "?" "index"
  | x => fun s => err "TypeError" s!"'{tpName x s}' object cannot be interpreted as an integer" s
def num : V → V | .b v => .i (if v then 1 else 0) | .sub t => .str t | x => x
def sym : Cmp → String | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!=" | .gt => ">" | .ge => ">="
/-- `==` and `!=`; the objects of the test are asked first when they are on the left, and else when the left one does not know. -/
def richCompare (a b : V) (c : Cmp) : M V :=
  let ask (n : Nat) (o : V) : M V := thn (fun s => say s!"o{n} {sym c} {show' 6 s o}" s) fun _ => act (obj C n).eq "eq"
  match a, b with
  | .o n, b => ask n b
  | a, .o n => ask n a
  | a, b => ret (.b (if c = .eq then num a = num b else num a ≠ num b))
/-- The first item that is x or that is equal to it -/
def find (x : V) : List V → Int → M Int
  | [], _ => err "ValueError" "sequence.index(x): x not in sequence"
  | a :: l, i => if a = x then ret i else thn (richCompare C a x .eq) fun r => thn (isTrue C r) fun r => if r then ret i else find x l (i + 1)
def seqIndex (ps x : V) : M Int := match ps with
  | .t _ => fun s => find C x (itemsOf ps s) 0 s
  | p => fun s => err "TypeError" s!"argument of type '{tpName p s}' is not iterable" s
def seqLen (x : V) : M Int := match x with
  | .t _ => fun s => (.ok (itemsOf x s).length, s)
  | .str t => ret t.length | .sub t => ret t.length
  | .o n => thn (say s!"len o{n}") fun _ => thn (act (obj C n).len "len") fun v => match v with
    | .i k => if k < 0 then err "ValueError" "__len__() should return >= 0" else if 2 ^ 63 - 1 < k then err "OverflowError" "cannot fit 'int' into an index-sized integer" else ret k | _ => err "?" "len"
  | x => fun s => err "TypeError" s!"object of type '{tpName x s}' has no len()" s
def concat (a b : V) : M V := match a with
  | .t _ => fun s => let r := newTup (itemsOf a s ++ itemsOf b s) s; (.ok r.1, r.2)
  | .str _ | .sub _ => err "TypeError" "can only concatenate str (not \"tuple\") to str"
  | x => fun s => err "TypeError" s!"'{tpName x s}' object can't be concatenated" s
/-- _Py_union_from_tuple() for two arguments that are no unions -/
def union (t : V) : M V := fun s =>
  let one (x : V) : M V := match x with
    | .none => ret (.ty "NoneType") | .ty n => ret (.ty n)
    | x => thn (imp C "typing") fun m => thn (attrOf C m "_type_check") fun f => callFn C W f [x, .str "Union[arg, ...]: each arg must be a type."]
  match itemsOf t s with
  | [a, b] => thn (one a) (fun a => thn (one b) fun b => ret (if a = b then a else .u a b)) s
  | _ => err "?" "union" s
def isStr (x : V) : Bool := match x with | .str _ | .sub _ => true | _ => false
end

/-- Everything outside of the file, with n more calls of it by an evaluator or a repr() -/
def level (C : Case) : Nat → World V X St
  | 0 => base default
  | n + 1 => base (level C n)
where
  base (W : World V X St) : World V X St :=
  { none := .none, noneType := .ty "NoneType", notImpl := .ni, noDefault := .nd, ofBool := .b
    typevarType := .ty "typing.TypeVar", paramspecType := .ty "typing.ParamSpec", tvtType := .ty "typing.TypeVarTuple", argsType := .ty "typing.ParamSpecArgs", kwargsType := .ty "typing.ParamSpecKwargs"
    typeOf := typeOf, tpName := tpName, isStr := fun x _ => isStr x, text := fun x _ => textOf x, isTuple := fun x _ => match x with | .t _ => true | _ => false, items := itemsOf
    str := fun t s => (.str t, s), newTuple := newTup
    tv := tvOf, putTv := fun x v s => match x with | .x n => { s with tvs := s.tvs.setIfInBounds n v } | _ => s, newTv := fun v s => (.x s.tvs.size, { s with tvs := s.tvs.push v })
    ps := fun x s => (psOf x s).2, putPs := fun x v s => match x with | .p n => { s with pss := s.pss.setIfInBounds n ((psOf x s).1, v) } | _ => s, newPs := fun t v s => (.p s.pss.size, { s with pss := s.pss.push (t, v) })
    origin := fun x s => (atOf x s).2, newAttr := fun t o s => (.at s.ats.size, { s with ats := s.ats.push (t, o) })
    value := constOf, newConst := fun v s => (.c s.cs.size, { s with cs := s.cs.push v })
    imp := imp C, getAttrString := attrOf C, call := callFn C W, getItem := getItem C, callNoArgs := callEv C (getter W), setAttr := fun x _ v s => (.ok (), { s with mods := (x, v) :: s.mods })
    isTrue := isTrue C, index := index C, repr := repr C W 6, strOf := strOf C W, typeRepr := typeRepr C W, richCompare := richCompare C, seqIndex := seqIndex C, seqLen := seqLen C, concat := concat
    iter := fun t s => (.ok (.it t), s), union := union C W, frame := fun _ => some (some (.f 1000)), fnModule := fun _ _ => C.module
    clearDict := fun _ s => s, clearWeak := fun _ s => s, drop := fun _ s => s, free := fun _ s => s }
  default : World V X St :=
  { none := .none, noneType := .none, notImpl := .none, noDefault := .none, ofBool := .b, typevarType := .none, paramspecType := .none, tvtType := .none, argsType := .none, kwargsType := .none, typeOf := typeOf, tpName := tpName, isStr := fun _ _ => false, text := fun x _ => textOf x, isTuple := fun _ _ => false, items := itemsOf
    str := fun t s => (.str t, s), newTuple := newTup, tv := tvOf, putTv := fun _ _ s => s, newTv := fun _ s => (.none, s), ps := fun x s => (psOf x s).2, putPs := fun _ _ s => s, newPs := fun _ _ s => (.none, s), origin := fun x s => (atOf x s).2, newAttr := fun _ _ s => (.none, s), value := constOf, newConst := fun _ s => (.none, s)
    imp := fun _ => err "DEEP" "", getAttrString := fun _ _ => err "DEEP" "", call := fun _ _ => err "DEEP" "", getItem := fun _ _ => err "DEEP" "", callNoArgs := fun _ => err "DEEP" "", setAttr := fun _ _ _ => err "DEEP" "", isTrue := fun _ => err "DEEP" "", index := fun _ => err "DEEP" "", repr := fun _ => err "DEEP" "", strOf := fun _ => err "DEEP" "", typeRepr := fun _ => err "DEEP" ""
    richCompare := fun _ _ _ => err "DEEP" "", seqIndex := fun _ _ => err "DEEP" "", seqLen := fun _ => err "DEEP" "", concat := fun _ _ => err "DEEP" "", iter := fun _ => err "DEEP" "", union := fun _ => err "DEEP" "", frame := fun _ => .none, fnModule := fun _ _ => .none, clearDict := fun _ s => s, clearWeak := fun _ s => s, drop := fun _ s => s, free := fun _ s => s }

end PyLean.CoreLibs.Tva.Real
