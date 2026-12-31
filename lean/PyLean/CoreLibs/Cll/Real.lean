import PyLean.CoreLibs.Cll.Proofs

/-! The world of difftest/corelibs_cll.py: callables that log what they get, modules, Python functions, bound methods, and an object with attributes -/

namespace PyLean.CoreLibs.Cll.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Cll

/-- c: a callable of the test; m: a module; f: fun, top, H.fun; h: an instance of H; H: the class; N: a class whose __new__ is a callable of the test; bm: a bound method; t: a tuple, whose items are the array of this number -/
inductive V | nul | none | i (n : Int) | str (s : String) | big | c (n : Nat) | m (n : Nat) | f (n : Nat) | h | H | N | bm (g self : V) | t (n : Nat) | d (n : Nat)
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  cause : Option (String × String) := Option.none
  deriving DecidableEq
structure Callee where
  /-- 0: vectorcall; 1: tp_call alone; 2: no call; 3: vectorcall without the flag -/
  kind : Nat
  ptr : Bool
  val : Option V
  exc : Option String
  badRepr : Bool
  deriving Inhabited
structure Case where
  cs : Array Callee
  /-- whether the name is a str, and the attribute of that name: nothing, an exception, or an object -/
  mods : Array (Bool × Option (Option V))
  inst : V
  cls : V
  stat : V
structure St where
  arrs : Array (List V) := #[]
  dicts : Array (List (V × V)) := #[]
  log : Array String := #[]
  deriving DecidableEq
def quote (s : String) : String := s!"'{s}'"
def dictOf (x : V) (s : St) : List (V × V) := match x with | .d n => s.dicts.getD n [] | _ => []
def itemsOf (x : V) (s : St) : List V := match x with | .t n => s.arrs.getD n [] | _ => []
def shown (s : St) : Nat → V → String
  | 0, _ => "deep"
  | n + 1, x => match x with
    | .nul => "NULL" | .none => "None" | .i v => toString v | .str t => quote t | .big => "big" | .c k => s!"c{k}" | .m k => s!"m{k}" | .f k => s!"f{k}" | .h => "h0" | .H => "H0" | .N => "N0" | .bm _ _ => "method"
    | .t _ => s!"({", ".intercalate ((itemsOf x s).map (shown s n))})"
    | .d _ => "{" ++ ", ".intercalate ((dictOf x s).map fun p => s!"{shown s n p.1}: {shown s n p.2}") ++ "}"
def show' (s : St) (x : V) : String := shown s 6 x
def tup (s : St) (l : List V) : String := s!"({", ".intercalate (l.map (show' s))})"
def put (l : List (V × V)) (k v : V) : List (V × V) := if l.any (fun p => p.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def newDict (l : List (V × V)) (s : St) : V × St := (.d s.dicts.size, { s with dicts := s.dicts.push (l.foldl (fun l p => put l p.1 p.2) []) })
def newTup (l : List V) (s : St) : V × St := (.t s.arrs.size, { s with arrs := s.arrs.push l })
def newArr (l : List V) (s : St) : Nat × St := (s.arrs.size, { s with arrs := s.arrs.push l })
def load (p : Ptr) (s : St) : V := if p.off < 0 then .nul else (s.arrs.getD p.arr []).getD p.off.toNat .nul
def vals (p : Option Ptr) (n k : Nat) (s : St) : List V := match p with | Option.none => [] | some p => (List.range k).map fun (i : Nat) => load (p.add ((n + i : Nat) : Int)) s
abbrev M (α : Type) := St → Except X α × St
def err {α} (c m : String) : M α := fun s => (.error ⟨c, m, Option.none⟩, s)
def say (t : String) (s : St) : St := { s with log := s.log.push t }
def bigName : String := "a" ++ String.ofList (List.replicate 120 'é')

section
variable (C : Case)
def callee (n : Nat) : Callee := C.cs.getD n default
/-- what a callable of the test gives behind its log -/
def ends (k : Nat) : M (Ret V X) := fun s => match (callee C k).val, (callee C k).exc with
  | some v, Option.none => (.ok (.val v), s)
  | Option.none, Option.none => (.ok .null, s)
  | Option.none, some e => (.error ⟨"Boom", e, Option.none⟩, s)
  | some v, some e => (.ok (.both v ⟨"Boom", e, Option.none⟩), s)
def tpName (x : V) (_ : St) : String := match x with
  | .nul => "NUL" | .none => "NoneType" | .i _ => "int" | .str _ => "str" | .big => bigName | .c k => (["m.Vec", "m.Tp", "m.No", "m.Off"].getD (callee C k).kind "?") | .m _ => "module" | .f _ => "function" | .h => "H" | .H | .N => "type" | .bm _ _ => "method" | .t _ => "tuple" | .d _ => "dict"
def canCall (x : V) (_ : St) : Bool := match x with | .c k => (callee C k).kind ≠ 2 | .f _ | .bm _ _ | .H | .N => true | _ => false
def runOp {α} (p : L X St α) : M α := fun s => match p.run 1000 s with
  | some (.ok a, s) => (.ok a, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new c m), s) => (.error ⟨c, m, Option.none⟩, s) | Option.none => (.error ⟨"STEPS", "", Option.none⟩, s)
/-- _PyEval_Vector() for the functions of the test -/
def evalV (f : V) (locals : Option V) (p : Option Ptr) (n : Nat) (kw : Option V) : M (Ret V X) := fun s =>
  let names := (kw.map fun k => itemsOf k s).getD []
  let (d, s') := newDict (names.zip (vals p n names.length s)) s
  let l := match locals with | Option.none => "NULL" | some _ => "globals"
  (.ok (.val (if f = .f 1 then .none else .i 7)), say s!"run {show' s f} {tup s (vals p 0 n s)} {show' s' d} {l}" s)
/-- an attribute as getattr() gives it -/
def getA (o : V) (n : String) : M V := fun s => match n with
  | "inst" => (.ok C.inst, s) | "num" => (.ok (.i 3), s) | "fun" => (.ok (.bm (.f 2) o), s) | "cls" => (.ok (.bm C.cls .H), s) | "stat" => (.ok C.stat, s)
  | n => (.error ⟨"AttributeError", s!"'H' object has no attribute '{n}'", Option.none⟩, s)
def nameOf (n : V) : String := match n with | .str t => t | _ => "?"
/-- _Py_VaBuildStack() for the formats of the test: O, and O in brackets -/
def build (f : String) (va : List V) : M (List V) :=
  let rec go : List Char → List V → Option (List V) → List V → M (List V)
    | [], _, _, out => fun s => (.ok out, s)
    | 'O' :: f, v :: va, Option.none, out => go f va Option.none (out ++ [v])
    | 'O' :: f, v :: va, some l, out => go f va (some (l ++ [v])) out
    | '(' :: f, va, _, out => go f va (some []) out
    | ')' :: f, va, l, out => fun s => let (t, s) := newTup (l.getD []) s; go f va Option.none (out ++ [t]) s
    | _, _, _, _ => err "SystemError" "bad format char passed to Py_BuildValue"
  go f.toList va Option.none []
def world (W : World V X St) : World V X St where
  tpName := tpName C
  isTuple x _ := match x with | .t _ => true | _ => false
  isDict x _ := match x with | .d _ => true | _ => false
  isStr x _ := match x with | .str _ => true | _ => false
  isModule x _ := match x with | .m _ => true | _ => false
  callable := canCall C
  items := itemsOf
  itemsPtr x _ := match x with | .t n => ⟨n, 0⟩ | _ => ⟨0, 0⟩
  pairs := dictOf
  newTuple := newTup
  fromItems names l s := let (d, s) := newDict (names.zip l) s; (.ok d, s)
  hasFlag x _ := match x with | .c k => (callee C k).kind = 0 | .f _ | .bm _ _ => true | _ => false
  hasOffset x _ := match x with | .c k => (callee C k).kind = 0 ∨ (callee C k).kind = 3 | .f _ | .bm _ _ => true | _ => false
  hasPtr x _ := match x with | .c k => (callee C k).ptr | _ => true
  vec x p nf kw := match x with
    | .c k => fun s =>
      let n := nargs nf
      let names := (kw.map fun k => itemsOf k s).getD []
      ends C k (say s!"vec c{k} {tup s (vals p 0 n s)} {match kw with | Option.none => "NULL" | some k => show' s k} {tup s (vals p n names.length s)}{if OFFSET ≤ nf then " +" else ""}" s)
    | .f _ => runOp (fns.functionVector W x p nf kw)
    | .bm g o => runOp (.val <$> fns.vectorPrepend W g o p nf kw)
    | _ => err "WORLD" "vec"
  tp x t kw := match x with
    | .c k => fun s => ends C k (say s!"tp c{k} {show' s t} {match kw with | Option.none => "NULL" | some k => show' s k}" s)
    | _ => err "WORLD" "tp"
  load := load
  store p v s := { s with arrs := s.arrs.modify p.arr fun l => l.set p.off.toNat v }
  newArr := newArr
  repr x := match x with
    | .c k => fun s => (if (callee C k).badRepr then .error ⟨"Boom", "repr", Option.none⟩ else .ok s!"<c{k}>", say s!"repr c{k}" s)
    | _ => err "WORLD" "repr"
  text x _ := nameOf x
  withCause e c s := (match e with | .new cl m => ⟨cl, m, some (c.cls, c.msg)⟩ | .out x => { x with cause := some (c.cls, c.msg) }, s)
  enter _ s := (.ok (), s)
  leave s := s
  moduleName x := match x with | .m k => if (C.mods.getD k (false, Option.none)).1 then fun s => (.ok (.str "mm"), s) else err "SystemError" "nameless module" | _ => err "WORLD" "name"
  optAttr x _ := match x with | .m k => (match (C.mods.getD k (false, Option.none)).2 with | Option.none => fun s => (.ok Option.none, s) | some Option.none => err "Boom" "mm" | some (some v) => fun s => (.ok (some v), s)) | _ => err "WORLD" "attr"
  attrString := getA C
  attr o n := getA C o (nameOf n)
  attrId := getA C
  method o n := match nameOf n with
    | "fun" => fun s => (.ok (some o, .f 2), s)
    | "cls" => fun s => (.ok (some .H, C.cls), s)
    | n => fun s => match getA C o n s with | (.ok v, s) => (.ok (Option.none, v), s) | (.error e, s) => (.error e, s)
  build := build
  optimized f _ := f ≠ .f 1
  globals _ _ := .none
  evalVector := evalV
def bottom : World V X St := let e : ∀ {α}, M α := err "WORLD" "deep"
  { tpName := fun _ _ => "", isTuple := fun _ _ => false, isDict := fun _ _ => false, isStr := fun _ _ => false, isModule := fun _ _ => false, callable := fun _ _ => false, items := fun _ _ => [], itemsPtr := fun _ _ => ⟨0, 0⟩, pairs := fun _ _ => [], newTuple := newTup, fromItems := fun _ _ => e,
    hasFlag := fun _ _ => false, hasOffset := fun _ _ => false, hasPtr := fun _ _ => false, vec := fun _ _ _ _ => e, tp := fun _ _ _ => e, load := load, store := fun _ _ s => s, newArr := newArr, repr := fun _ => e, text := fun _ _ => "", withCause := fun _ c s => (c, s), enter := fun _ => e, leave := id,
    moduleName := fun _ => e, optAttr := fun _ _ => e, attrString := fun _ _ => e, attr := fun _ _ => e, attrId := fun _ _ => e, method := fun _ _ => e, build := fun _ _ => e, optimized := fun _ _ => false, globals := fun _ _ => .none, evalVector := fun _ _ _ _ _ => e }
def level : Nat → World V X St
  | 0 => bottom
  | n + 1 => world C (level n)
end
end PyLean.CoreLibs.Cll.Real
