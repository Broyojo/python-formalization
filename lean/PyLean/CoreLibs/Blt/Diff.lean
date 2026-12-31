import PyLean.CoreLibs.Blt.Rows
import PyLean.DiffCore

/-! Difftest of Blt, difftest/corelibs_builtins.py. The outside is a world with the ordinary values and stand-ins: a method of a stand-in is written to the log and answers what is next on the tape of the case. -/

namespace PyLean.CoreLibs.Blt.Diff

open Lean PyLean PyLean.Diff
open PyLean.Binary64 (F64)

abbrev D (α : Type) := Except String α
/-- isub and fsub are of a subclass of int and float; l is a list of the case, li an iterator over one, x a stand-in with all methods, p an object of a class with this name and no method, fn a function. -/
inductive V | none | boolT | b (v : Bool) | i (v : Int) | isub (v : Int) | f (v : F64) | fsub (v : F64) | c (a b : F64) | s (v : String) | y (v : String) | a (v : String) | l (k : Nat) | li (k : Nat) | x (n : Nat) | p (n : Nat) (name : String) | fn (name : String)
  deriving DecidableEq, Inhabited
inductive X | py (cls msg : String) | tape (kind : String) (n : Nat)
  deriving DecidableEq
inductive T | val (v : V) | raise (kind : String) (n : Nat)
structure St where
  lists : Array (List V)
  given : Nat
  iters : Array (List V) := #[]
  tape : List T
  log : Array Json := #[]
  tuples : Array (List V × Nat) := #[]
  kept : List Nat := []

def arr (l : List Json) : Json := .arr l.toArray
def flE (f : F64) : Json := if f.isNaN then "nan" else toString f.bits
partial def enc (s : St) : V → Json
  | .none => arr ["n"] | .boolT => arr ["T"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .isub v => arr ["I", toString v] | .f v => arr ["f", flE v] | .fsub v => arr ["F", flE v] | .c a b => arr ["c", flE a, flE b]
  | .s v => arr ["s", v] | .y v => arr ["y", v] | .a v => arr ["a", v]
  | .l k => if k < s.given then arr ["l", k] else arr ["new", arr (s.lists[k]!.map (enc s))]
  | .li k => arr ["it", arr (s.iters[k]!.map (enc s))]
  | .x n => arr ["x", n] | .p n t => arr ["p", n, t] | .fn t => arr ["fn", t]
def tname : V → String
  | .none => "NoneType" | .boolT => "type" | .b _ => "bool" | .i _ => "int" | .isub _ => "IntSub" | .f _ => "float" | .fsub _ => "FloatSub" | .c _ _ => "complex" | .s _ => "str" | .y _ => "bytes" | .a _ => "bytearray"
  | .l _ => "list" | .li _ => "list_iterator" | .x _ => "Stand" | .p _ n => n | .fn _ => "function"
def cut100 (s : String) : String := String.ofList (cutUtf8 100 s.toList)
def te (m : String) : Except X α := .error (.py "TypeError" m)
/-- A method of a stand-in -/
def pop (f : String) (args : List V) (names : List String) (dflt : T) (s : St) : Except X V × St :=
  let s := { s with log := s.log.push (arr [f, arr (args.map (enc s)), arr (names.map (fun (x : String) => (x : Json)))]) }
  let (t, s) := match s.tape with | [] => (dflt, s) | t :: r => (t, { s with tape := r })
  match t with | .val v => (.ok v, s) | .raise k n => (.error (.tape k n), s)
def asX (r : Except X V × St) : Except X V × St := match r with | (.ok (.x n), s) => (.ok (.x n), s) | (.ok _, s) => (.ok (.x 900), s) | r => r
def asBool : V → Bool | .b v => v | .i v => v ≠ 0 | _ => false
inductive Num | r (q : Rat) | inf (neg : Bool) | nan
def fnum (f : F64) : Num := if f.isNaN then .nan else if f.isInf then .inf f.sign else .r f.toRat
def num : V → Option Num | .b v => some (.r (v.toInt : Rat)) | .i v => some (.r v) | .isub v => some (.r v) | .f v => some (fnum v) | .fsub v => some (fnum v) | _ => none
def Num.less : Num → Num → Bool | .r a, .r b => decide (a < b) | .r _, .inf n => !n | .inf n, .r _ => n | .inf a, .inf b => a && !b | _, _ => false
/-- a < b, or a > b as `sym` -/
def less (gt : Bool) (a b : V) (s : St) : Except X V × St :=
  let me := if gt then "gt" else "lt"
  match a, b with
  | .x _, _ => pop me [a, b] [] (.val (.b false)) s
  | _, .x _ => pop (if gt then "lt" else "gt") [b, a] [] (.val (.b false)) s
  | .s u, .s v => (.ok (.b (if gt then decide (v < u) else decide (u < v))), s)
  | _, _ => match num a, num b with
    | some u, some v => (.ok (.b (if gt then v.less u else u.less v)), s)
    | _, _ => (te s!"'{if gt then ">" else "<"}' not supported between instances of '{cut100 (tname a)}' and '{cut100 (tname b)}'", s)
def intOf : V → Option Int | .b v => some v.toInt | .i v => some v | .isub v => some v | _ => none
def fltOf (v : V) : Option (Except X F64) := match v with
  | .f v => some (.ok v)
  | .fsub v => some (.ok v)
  | v => (intOf v).map fun i => let r := F64.ofInt i; if r.isInf then .error (.py "OverflowError" "int too large to convert to float") else .ok r
def add (a b : V) (s : St) : Except X V × St :=
  let bad : Except X V := te s!"unsupported operand type(s) for +: '{cut100 (tname a)}' and '{cut100 (tname b)}'"
  match a, b with
  | .x _, _ => pop "add" [a, b] [] (.val (.x 901)) s
  | _, .x _ => pop "radd" [b, a] [] (.val (.x 901)) s
  | .s u, .s v => (.ok (.s (u ++ v)), s)
  | .s _, _ => (te s!"can only concatenate str (not \"{cut200 (tname b)}\") to str", s)
  | .l u, .l v => (.ok (.l s.lists.size), { s with lists := s.lists.push (s.lists[u]! ++ s.lists[v]!) })
  | .l _, _ => (te s!"can only concatenate list (not \"{cut200 (tname b)}\") to list", s)
  | .c u v, .c w z => (.ok (.c (F64.add u w) (F64.add v z)), s)
  | .c u v, _ => match fltOf b with | some (.ok w) => (.ok (.c (F64.add u w) v), s) | some (.error e) => (.error e, s) | none => (bad, s)
  | _, .c u v => match fltOf a with | some (.ok w) => (.ok (.c (F64.add w u) v), s) | some (.error e) => (.error e, s) | none => (bad, s)
  | _, _ => match intOf a, intOf b with
    | some u, some v => (.ok (.i (u + v)), s)
    | _, _ => match fltOf a, fltOf b with
      | some (.error e), some _ => (.error e, s)
      | some _, some (.error e) => (.error e, s)
      | some (.ok u), some (.ok v) => (.ok (.f (F64.add u v)), s)
      | _, _ => (bad, s)
def itemsOf (v : V) (s : St) : Option (List V) := match v with | .l k => some s.lists[k]! | .s t => some (t.toList.map fun c => .s (String.singleton c)) | _ => none
def isStop : X → Bool | .py c _ => c == "StopIteration" | .tape k _ => k == "stop" || k == "substop"
def iter (v : V) (s : St) : Except X V × St := match v with
  | .x _ => asX (pop "iter" [v] [] (.val v) s)
  | .li _ => (.ok v, s)
  | _ => match itemsOf v s with
    | some l => (.ok (.li s.iters.size), { s with iters := s.iters.push l })
    | none => (te s!"'{cut200 (tname v)}' object is not iterable", s)
def next (v : V) (s : St) : Except X (Option V) × St := match v with
  | .x _ => match pop "next" [v] [] (.raise "stop" 0) s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => (.error e, s)
  | .li k => match s.iters[k]! with | [] => (.ok none, s) | a :: l => (.ok (some a), { s with iters := s.iters.set! k l })
  | _ => (te "NEXT OF NO ITERATOR", s)
def truth (v : V) (s : St) : Except X Bool × St := match v with
  | .x _ => match pop "bool" [v] [] (.val (.b false)) s with | (.ok v, s) => (.ok (asBool v), s) | (.error e, s) => (.error e, s)
  | .none => (.ok false, s)
  | .s t => (.ok (t ≠ ""), s) | .y t => (.ok (t ≠ ""), s) | .a t => (.ok (t ≠ ""), s)
  | .l k => (.ok (!s.lists[k]!.isEmpty), s)
  | .c a b => (.ok (!(a.isZero && b.isZero)), s)
  | v => match num v with | some (.r q) => (.ok (q ≠ 0), s) | _ => (.ok true, s)
def call (f : V) (args : List V) (kw : List (String × V)) (s : St) : Except X V × St := match f with
  | .x _ => pop "call" (f :: args ++ kw.map (·.2)) (kw.map (·.1)) (.val .none) s
  | .fn "count" => (.ok (.i args.length), s)
  | .fn "first" => match args with | a :: _ => (.ok a, s) | [] => (te "FIRST OF NONE", s)
  | .fn "neg" => match args with
    | [.i v] => (.ok (.i (-v)), s) | [.isub v] => (.ok (.i (-v)), s) | [.b v] => (.ok (.i (-v.toInt)), s) | [.f v] => (.ok (.f v.neg), s) | [.fsub v] => (.ok (.f v.neg), s) | [.c u v] => (.ok (.c u.neg v.neg), s)
    | [.x _] => (te "bad operand type for unary -: 'Stand'", s)
    | [v] => (te s!"bad operand type for unary -: '{cut200 (tname v)}'", s)
    | l => (te s!"_operator.neg() takes exactly one argument ({l.length} given)", s)
  | _ => (te s!"'{cut200 (tname f)}' object is not callable", s)
/-- PySequence_List() -/
def drain (it : V) : Nat → List V → St → Except X (List V) × St
  | 0, _, s => (te "STEPS", s)
  | n + 1, d, s => match next it s with
    | (.ok none, s) => (.ok d.reverse, s)
    | (.ok (some v), s) => drain it n (v :: d) s
    | (.error e, s) => if isStop e then (.ok d.reverse, s) else (.error e, s)
def suggest (known : List String) (k : String) : Option String :=
  let t := [("strct", "strict"), ("stric", "strict"), ("Strict", "strict"), ("keys", "key"), ("kee", "key"), ("Key", "key"), ("defalt", "default"), ("defaults", "default"), ("revers", "reverse")]
  match t.lookup k with | some g => if known.contains g then some g else none | none => none
/-- list.sort() for the items that the test gives it -/
def sortItems (l : List V) (kw : List (String × V)) (s : St) : Except X (List V) × St :=
  if 2 < kw.length then (te (manyKeywords "sort" 2 kw.length), s) else
  match kw.find? fun p => p.1 ≠ "key" ∧ p.1 ≠ "reverse" with
  | some (k, _) => (te (match suggest ["key", "reverse"] k with | some g => s!"sort() got an unexpected keyword argument '{k}'. Did you mean '{g}'?" | none => s!"sort() got an unexpected keyword argument '{k}'"), s)
  | none => match (match kw.lookup "reverse" with | some r => truth r s | none => (.ok false, s)) with
    | (.error e, s) => (.error e, s)
    | (.ok rev, s) =>
      let rec keys : List V → St → Except X (List (V × V)) × St
        | [], s => (.ok [], s)
        | v :: l, s => match ((match kw.lookup "key" with | some .none => (.ok v, s) | some k => call k [v] [] s | none => (.ok v, s)) : Except X V × St) with
          | (.error e, s) => (.error e, s)
          | (.ok w, s) => match keys l s with | (.ok r, s) => (.ok ((w, v) :: r), s) | (.error e, s) => (.error e, s)
      match keys l s with
      | (.error e, s) => (.error e, s)
      | (.ok ps, s) =>
        let ps := if rev then ps.reverse else ps
        let first : Except X V := match ps with | a :: b :: _ => (less false b.1 a.1 s).1 | _ => .ok .none
        match first with
        | .error e => (.error e, s)
        | .ok _ =>
          let r := ps.mergeSort fun a b => match (less false b.1 a.1 s).1 with | .ok (.b true) => false | _ => true
          (.ok ((if rev then r.reverse else r).map (·.2)), s)
def sort (v : V) (kw : List (String × V)) (s : St) : Except X Unit × St := match v with
  | .l k => (match sortItems s.lists[k]! kw s with | (.ok r, s) => (.ok (), { s with lists := s.lists.set! k r }) | (.error e, s) => (.error e, s))
  | _ => (te "NO LIST", s)
def world : World V X St where
  none := .none
  boolT := .boolT
  ofBool := .b
  kind | .i v => .intExact v | .b v => .bool v | .isub v => .intSub v | .f v => .flt v | .fsub v => .fltSub v | .c a b => .cplx a b | .s _ => .str | .y _ => .bytes | .a _ => .bytearray | _ => .other
  tname v _ := tname v
  isStop := isStop
  iter := iter
  next := next
  truth := truth
  call := call
  lt := less false
  gt := less true
  add := add
  callable | .x _ => true | .fn _ => true | .boolT => true | _ => false
  isIter | .x _ => true | .li _ => true | _ => false
  hasAnext | .x _ => true | _ => false
  aiter v s := match v with | .x _ => asX (pop "aiter" [v] [] (.val v) s) | _ => (te s!"'{cut200 (tname v)}' object is not an async iterable", s)
  anext v s := pop "anext" [v] [] (.val .none) s
  toList v s := match iter v s with
    | (.ok it, s) => (match drain it 5000 [] s with | (.ok r, s) => (.ok (.l s.lists.size), { s with lists := s.lists.push r }) | (.error e, s) => (.error e, s))
    | (.error e, s) => (.error e, s)
  sort := sort
  ofInt := .i
  ofFlt := .f
  ofCplx := .c
  suggest := suggest
def tuples : Tuples V St where
  get t s := s.tuples[t]!.1
  shared t s := s.tuples[t]!.2 > 1
  new n s := (s.tuples.size, { s with tuples := s.tuples.push (List.replicate n .none, 1) })
  set t i x s := { s with tuples := s.tuples.modify t fun p => (p.1.set i x, p.2) }
  hold t s := { s with tuples := s.tuples.modify t fun p => (p.1, p.2 + 1) }
  drop t s := { s with tuples := s.tuples.modify t fun p => (p.1, p.2 - 1) }

def list (f : Json → D α) (j : Json) : D (List α) := do (← j.getArr?).toList.mapM f
def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "T", [] => return .boolT
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "I", [v] => match (← v.getStr?).toInt? with | some i => return .isub i | none => .error "int"
    | "f", [v] => return .f (← fl v)
    | "F", [v] => return .fsub (← fl v)
    | "c", [v, w] => return .c (← fl v) (← fl w)
    | "s", [v] => return .s (← v.getStr?)
    | "y", [v] => return .y (← v.getStr?)
    | "a", [v] => return .a (← v.getStr?)
    | "l", [v] => return .l (← v.getNat?)
    | "li", [v] => return .li (← v.getNat?)
    | "x", [v] => return .x (← v.getNat?)
    | "p", [v, n] => return .p (← v.getNat?) (← n.getStr?)
    | "fn", [v] => return .fn (← v.getStr?)
    | s, _ => .error ("val " ++ s)
where fl (j : Json) : D F64 := do match (← j.getStr?).toNat? with | some n => return F64.ofBits n | none => .error "bits"
def tapeJ (j : Json) : D T := do match (← j.getArr?).toList with | [t, k, n] => if (← t.getStr?) = "raise" then return .raise (← k.getStr?) (← n.getNat?) else return .val (← valJ j) | _ => return .val (← valJ j)
def kwJ (j : Json) : D (List (String × V)) := list (fun p => do match (← p.getArr?).toList with | [k, v] => return (← k.getStr?, ← valJ v) | _ => .error "kw") j
def encX : Exc X → Json
  | .new c m => arr ["raise", c, m]
  | .out (.py c m) => arr ["raise", c, m]
  | .out (.tape k n) => arr ["raise", (if k = "stop" then "StopIteration" else if k = "substop" then "SubStop" else "Boom"), s!"#{n}"]
def encR (f : St → α → Json) (r : Option (Res X St α)) (s0 : St) : Json × St := match r with | none => ("STEPS", s0) | some (.ok a, s) => (f s a, s) | some (.error e, s) => (encX e, s)
def logE (s : St) : Json := arr s.log.toList
def fuel : Nat := 5000
def one (f : St → α → Json) (p : L X St α) (s : St) : Json := let (j, s) := encR f (p.run fuel s) s; arr [j, logE s]
def madeE (s : St) : Made V → Json | .obj v => enc s v | .callIter a b => arr ["ci", enc s a, enc s b] | .anextAwaitable a b => arr ["aw", enc s a, enc s b]
def redE (name own : String) (s : St) (r : Reduced V) : Json := arr ["red", name, (match r.args with | .fresh _ => "new" | .own _ => own), arr (r.args.items.map (enc s)), (match r.state with | none => .null | some v => enc s v)]
/-- One step of a test of an object: a next item (kept or not), `__reduce__`, `__setstate__` -/
inductive Step | next (keep : Bool) | reduce | set (v : V)
def stepJ (j : Json) : D Step := do match (← j.getArr?).toList with
  | [t] => if (← t.getStr?) = "reduce" then return .reduce else .error "step"
  | [t, v] => if (← t.getStr?) = "next" then return .next (← v.getBool?) else return .set (← valJ v)
  | _ => .error "step"
/-- The end of an iterator without an exception, as `__next__` shows it -/
def ended : Json := arr ["raise", "StopIteration", ""]
def steps {σ : Type} (nxt : σ → L X St (Option α)) (out : St → α → Json) (fin : α → Bool → St → St) (red : σ → Reduced V) (set : σ → V → L X St (Except X V × σ)) (name own : String) : List Step → σ → List Json → St → List Json × St
  | [], _, d, s => (d.reverse, s)
  | .next keep :: l, o, d, s => match (nxt o).run fuel s with
    | none => (["STEPS"], s)
    | some (.ok none, s) => steps nxt out fin red set name own l o (ended :: d) s
    | some (.ok (some a), s) => steps nxt out fin red set name own l o (out s a :: d) (fin a keep s)
    | some (.error e, s) => steps nxt out fin red set name own l o (encX e :: d) s
  | .reduce :: l, o, d, s => steps nxt out fin red set name own l o (redE name own s (red o) :: d) s
  | .set v :: l, o, d, s => match (set o v).run fuel s with
    | some (.ok (r, o), s) => steps nxt out fin red set name own l o ((match r with | .ok v => enc s v | .error e => encX (.out e)) :: d) s
    | _ => (["STEPS"], s)
def handler : Handler := fun fn j => some do
  let args ← list valJ (← field j "args")
  let kw0 ← kwJ (← field j "kw")
  let kw := if kw0.isEmpty then none else some kw0
  let ls ← list (list valJ) (← field j "lists")
  let its ← list (list valJ) (← field j "iters")
  let s : St := { lists := ls.toArray, given := ls.length, iters := its.toArray, tape := ← list tapeJ (← field j "tape") }
  let st ← list stepJ (← field j "steps")
  let mode ← getStr j "mode"
  let ok (j : Json) : Json := Json.mkObj [("ok", j)]
  let run {σ α : Type} (mk : L X St σ) (k : σ → St → List Json × St) (_ : α) : Json := match mk.run fuel s with
    | none => "STEPS"
    | some (.error e, s) => arr [encX e, logE s]
    | some (.ok o, s) => let (r, s) := k o s; arr [arr r, logE s]
  let ty := V.fn "type"
  match fn, args with
  | "all", [x] => return ok (one enc (builtinAll world x) s)
  | "any", [x] => return ok (one enc (builtinAny world x) s)
  | "next", _ => return ok (one enc (builtinNext world args) s)
  | "iter", _ => return ok (one madeE (builtinIter world args) s)
  | "aiter", [x] => return ok (one enc (builtinAiter world x) s)
  | "anext", [x] => return ok (one madeE (builtinAnext world x none) s)
  | "anext", [x, d] => return ok (one madeE (builtinAnext world x (some d)) s)
  | "min", _ => return ok (one enc (builtinMin world args kw) s)
  | "max", _ => return ok (one enc (builtinMax world args kw) s)
  | "sorted", _ => return ok (one enc (builtinSorted world args kw) s)
  | "sum", [x] => return ok (one enc (builtinSum world x none) s)
  | "sum", [x, d] => return ok (one enc (builtinSum world x (some d)) s)
  | "filter", _ =>
    let mk := if mode = "call" then filterVectorcall world args kw else filterNew world (mode = "init") args kw
    return ok (run mk (steps (filterNext world) enc (fun _ _ s => s) (filterReduce world ty) (fun o _ => return (.ok .none, o)) "filter" "own" st · []) ())
  | "map", _ =>
    let mk := if mode = "call" then mapVectorcall world args kw else mapNew world args kw
    return ok (run mk (steps (mapNext world) enc (fun _ _ s => s) (mapReduce world ty) (mapSetstate world) "map" "own" st · []) ())
  | "zip", _ =>
    return ok (run (zipNew world tuples args kw) (fun z s =>
      let (r, s) := steps (zipNext world tuples) (fun s t => arr ["z", t == z.result, arr (s.tuples[t]!.1.map (enc s))]) (fun t keep s => if keep then { s with kept := t :: s.kept } else tuples.drop t s) (zipReduce world ty) (zipSetstate world) "zip" "own" st z [] s
      let kept := s.kept.reverse.map fun t => arr (s.tuples[t]!.1.map (enc s))
      (r ++ [arr kept], s)) ())
  | f, _ => .error ("fn " ++ f)
end PyLean.CoreLibs.Blt.Diff
