import PyLean.CoreLibs.Cvar.Real

/-!
Difftest of Cvar, difftest/corelibs_cvar.py. A case is a program: a list of operations, and functions with a list of operations each, which run() calls. The objects are told by the number of the
order in which the case has seen them. Each operation puts its answer, the log of the stand-ins, what the two watchers have seen and the reports of unraisable exceptions into the output.
-/

namespace PyLean.CoreLibs.Cvar.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Hamt.Real PyLean.CoreLibs.Cvar.Real

def arr (l : List Json) : Json := .arr l.toArray
def fuel : Nat := 100000
/-- The number of a context in the order in which the case has seen them -/
def know (n : Nat) (s : T) : Nat × T := match s.2.known.findIdx? (· = n) with
  | some i => (i, s)
  | none => (s.2.known.size, (s.1, { s.2 with known := s.2.known.push n }))
/-- The mark of a context in a text gets the number that the case knows it by. -/
def text (t : String) (s : T) : String × T := match t.splitOn "\x01" with
  | a :: l => l.foldl (fun (r, s) p => match p.splitOn "\x02" with
    | n :: rest => let (i, s) := know n.toNat! s; (r ++ s!"C{i}" ++ "\x02".intercalate rest, s)
    | [] => (r, s)) (a, s)
  | [] => ("", s)
def enc (v : V) (s : T) : Json × T := match v with
  | .none => (arr ["n"], s) | .ni => (arr ["ni"], s) | .b v => (arr ["b", v], s) | .i v => (arr ["i", toString v], s) | .k n => (arr ["k", n], s) | .s t => (arr ["s", t], s) | .miss => (arr ["miss"], s)
  | .v n _ => (arr ["v", n], s) | .t n => (arr ["t", n], s) | .c n => let (i, s) := know n s; (arr ["c", i], s) | .f n => (arr ["f", n], s)
  | .p n => match s.1.tups[n]? with
    | some (a, b) =>
      let one (v : V) (s : T) : Json × T := match v with
        | .v n _ => (arr ["v", n], s) | .t n => (arr ["t", n], s) | .c n => let (i, s) := know n s; (arr ["c", i], s) | .i v => (arr ["i", toString v], s) | .k n => (arr ["k", n], s) | .s t => (arr ["s", t], s) | .none => (arr ["n"], s) | .miss => (arr ["miss"], s) | _ => (arr ["?"], s)
      let (x, s) := one a s; let (y, s) := one b s; (arr ["p", x, y], s)
    | none => (arr ["?"], s)
  | _ => (arr ["?"], s)
def encAll (l : List V) (s : T) : List Json × T := l.foldl (fun (r, s) v => let (j, s) := enc v s; (r ++ [j], s)) ([], s)
def excX (e : X) (s : T) : Json × T := match e with
  | .py c m => let (m, s) := text m s; (arr ["raise", c, m], s)
  | .key v => let (j, s) := enc v s; (arr ["arg", "KeyError", j], s)
  | .self v => let (j, s) := enc v s; (arr ["self", j], s)
  | .arg c v => let (j, s) := enc v s; (arr ["arg", c, j], s)
def result {α : Type} (f : α → T → Json × T) (r : Option (Res X T α)) (s0 : T) : Json × T := match r with
  | none => ("steps", s0)
  | some (.ok v, s) => f v s
  | some (.error (.new c m), s) => let (m, s) := text m s; (arr ["raise", c, m], s)
  | some (.error (.out e), s) => excX e s
def pick {α : Type} (l : Array α) (n : Nat) : Option α := l[n % l.size]?
/-- A reference to an object of the case: a number is taken modulo how many there are; without any it is None. -/
def dec (j : Json) (s : T) : Except String V := do
  match (← j.getArr?).toList with
  | [.str "n"] => return .none
  | [.str "miss"] => return .miss
  | [.str "i", v] => match (← v.getStr?).toInt? with | some v => return .i v | none => .error "int"
  | [.str "s", t] => return .s (← t.getStr?)
  | [.str "k", n] => return .k (← n.getNat?)
  | [.str "f", n] => return .f (← n.getNat?)
  | [.str "v", n] => let n ← n.getNat?; return match s.2.vars.size with | 0 => .none | k => .v (n % k) (s.2.vars.getD (n % k) noVar).hash
  | [.str "t", n] => let n ← n.getNat?; return match s.2.toks.size with | 0 => .none | k => .t (n % k)
  | [.str "vlast", _] => return match s.2.vars.size with | 0 => .none | k => .v (k - 1) (s.2.vars.getD (k - 1) noVar).hash
  | [.str "tlast", _] => return match s.2.toks.size with | 0 => .none | k => .t (k - 1)
  | [.str "clast", _] => return match s.2.known.back? with | some c => .c c | none => .none
  | [.str "c", n] => return match pick s.2.known (← n.getNat?) with | some c => .c c | none => .none
  | _ => .error "value"
/-- All that a new iterator gives -/
def drain (W : World V X T) (i : V) : Nat → T → List V → List V × T
  | 0, s, l => (l, s)
  | n + 1, s, l => match (iternext_ W.H i).run fuel s with
    | some (.ok v, s) => drain W i n s (l ++ [v])
    | some (_, s) => (l, s)
    | none => (l, s)
def obj (v : V) (s : T) : Json × T := enc v s
def str (t : String) (s : T) : Json × T := let (t, s) := text t s; (arr ["str", t], s)
def num (n : Int) (s : T) : Json × T := (arr ["i", toString n], s)
def iterAll (W : World V X T) (i : V) (s : T) : Json × T := let (l, s) := drain W i 500 s []; let (l, s) := encAll l s; (arr l, s)
def option (o : Option V) (s : T) : Json × T := match o with | none => (arr ["null"], s) | some v => enc v s
def unit (_ : Unit) (s : T) : Json × T := (arr ["n"], s)
/-- `==` and `!=` of two objects: the method of the left one, of the right one, then identity -/
def operator (W : World V X T) (a b : V) (c : Cmp) : L X T V := do
  let isC : V → Bool := fun v => match v with | V.c _ => true | _ => false
  let r ← if isC a then ctxCompare_ W a b c else pure .ni
  let r ← if r = .ni ∧ isC b then ctxCompare_ W b a c else pure r
  let mine ← withS fun s => match b with
    | .k _ => if W.isStr b s = true then return none else do let r ← op (W.H.eq b a); return some (V.b (if c = .eq then r else !r))
    | _ => return none
  if r = .ni then if let some r := mine then return r
  if r ≠ .ni then return r else return .b (if c = .eq then a = b else a ≠ b)
/-- The watcher functions of _testcapi: one of the two that log is added only while it is not there. -/
def addW (W : World V X T) (kind : Nat) (s : T) : Json × T :=
  if kind < 2 ∧ s.2.ids.getD kind (-1) ≠ -1 then (arr ["skip"], s)
  else result (fun (i : Nat) s => (arr ["i", toString i], if kind < 2 then (s.1, { s.2 with ids := s.2.ids.set kind i }) else s)) ((addWatcher_ W (.i kind)).run fuel s) s
def clearW (W : World V X T) (id : Int) (s : T) : Json × T :=
  result (fun _ s => (arr ["n"], (s.1, { s.2 with ids := s.2.ids.map fun i => if i = id then -1 else i }))) ((clearWatcher_ W id).run fuel s) s
/-- What came up since the last operation -/
def flush (s : T) : List Json × T :=
  let (log, s) := s.1.log.toList.foldl (fun (r, s) (f, a, b) => let (l, s) := encAll [a, b] s; (r ++ [arr (.str f :: l)], s)) (([] : List Json), s)
  let (a, s) := encAll s.2.seen0.toList s
  let (b, s) := encAll s.2.seen1.toList s
  let (u, s) := s.2.un.toList.foldl (fun (r, s) (e, m, x) => let (j, s) := (match x with | .none => (.str "None", s) | _ => (.str "C", s) : Json × T); (r ++ [arr [.str e, .str m, j]], s)) (([] : List Json), s)
  ([arr log, arr a, arr b, arr u], ({ s.1 with log := #[] }, { s.2 with seen0 := #[], seen1 := #[], un := #[] }))
def emit (name : String) (r : Json) (s : T) : T := let (l, s) := flush s; (s.1, { s.2 with out := s.2.out.push (arr (.str name :: r :: l)) })
/-- One operation. body runs the operations of a function in another thread. -/
def one (W : World V X T) (body : Nat → T → T) (j : Json) (s : T) : Except String (Json × T) := do
  let l := (← j.getArr?).toList
  let name ← match l.head? with | some n => n.getStr? | none => .error "op"
  let vals (j : Json) : Except String (List V) := do (← j.getArr?).toList.mapM fun j => dec j s
  let kws (j : Json) : Except String (List (String × V)) := do (← j.getArr?).toList.mapM fun j => do match (← j.getArr?).toList with | [k, v] => return (← k.getStr?, ← dec v s) | _ => .error "kw"
  let go {α : Type} (f : α → T → Json × T) (p : L X T α) : Except String (Json × T) := return result f (p.run fuel s) s
  /- A method is found on the type of its object. -/
  let meth (o : V) (is : V → T → Bool) (r : Except String (Json × T)) : Except String (Json × T) := if is o s then r else return (arr ["skip"], s)
  match name, l.tail with
  | "var", [a, k] => go obj (varTpNew_ W (← vals a) (← kws k))
  | "cvar", [n, d] =>
    let d ← vals d
    go obj (varNew_ W ((← (← n.getArr?).mapM (·.getNat?)).toList.map (·.toUInt8)) d.head?)
  | "get", [v, a] => let v ← dec v s; meth v W.isVar (go obj (pyGet_ W v (← vals a)))
  | "cget", [v, a] => go option (varGet_ W (← dec v s) (← vals a).head?)
  | "set", [v, x] => let v ← dec v s; meth v W.isVar (go obj (varSet_ W v (← dec x s)))
  | "cset", [v, x] => go obj (varSet_ W (← dec v s) (← dec x s))
  | "reset", [v, t] => let v ← dec v s; meth v W.isVar (go obj (pyReset_ W v (← dec t s)))
  | "creset", [v, t] => go unit (varReset_ W (← dec v s) (← dec t s))
  | "vname", [v] => let v ← dec v s; meth v W.isVar (return enc (W.var v s).name s)
  | "hash", [v] => let v ← dec v s; meth v W.isVar (go num (varTpHash_ W v))
  | "vrepr", [v] => let v ← dec v s; meth v W.isVar (go str (varRepr_ W v))
  | "tnew", [a, k] => go obj (tokNew_ W .none (← vals a) (← kws k))
  | "trepr", [t] => let t ← dec t s; meth t W.isTok (go str (tokRepr_ W t))
  | "tvar", [t] => let t ← dec t s; meth t W.isTok (go obj (tokVar_ W t))
  | "told", [t] => let t ← dec t s; meth t W.isTok (go obj (tokOld_ W t))
  | "tenter", [t] => let t ← dec t s; meth t W.isTok (go obj (tokEnter_ W t))
  | "texit", [t, a, b, c] => let t ← dec t s; meth t W.isTok (go obj (tokExit_ W t (← dec a s) (← dec b s) (← dec c s)))
  | "miss", [] => go obj (getMissing_ W)
  | "mrepr", [] => go str (missingRepr_ W .miss)
  | "ctx", [a, k] => go obj (ctxNew_ W (← vals a) (← kws k))
  | "cnew", [] => go obj (newEmpty_ W)
  | "current", [] => go obj (copyCurrent_ W)
  | "ccurrent", [] => go obj (copyCurrent_ W)
  | "copy", [c] => let c ← dec c s; meth c W.isCtx (go obj (copyOf_ W c))
  | "ccopy", [c] => go obj (copy_ W (← dec c s))
  | "item", [c, k] => let c ← dec c s; meth c W.isCtx (go obj (ctxItem_ W c (← dec k s)))
  | "has", [c, k] => let c ← dec c s; meth c W.isCtx (go (fun b s => (arr ["b", .bool b], s)) (ctxHas_ W c (← dec k s)))
  | "cxget", [c, a] => let c ← dec c s; meth c W.isCtx (go obj (ctxGet_ W c (← vals a)))
  | "len", [c] => let c ← dec c s; meth c W.isCtx (go num (ctxLen_ W c))
  | "iter", [c] => let c ← dec c s; meth c W.isCtx (go (iterAll W) (ctxIter_ W .keys c))
  | "keys", [c] => let c ← dec c s; meth c W.isCtx (go (iterAll W) (ctxIter_ W .keys c))
  | "values", [c] => let c ← dec c s; meth c W.isCtx (go (iterAll W) (ctxIter_ W .values c))
  | "items", [c] => let c ← dec c s; meth c W.isCtx (go (iterAll W) (ctxIter_ W .items c))
  | "eq", [a, b] => let a ← dec a s; meth a W.isCtx (do go obj (operator W a (← dec b s) .eq))
  | "ne", [a, b] => let a ← dec a s; meth a W.isCtx (do go obj (operator W a (← dec b s) .ne))
  | "slt", [a, b] => let a ← dec a s; meth a W.isCtx (go obj (ctxCompare_ W a (← dec b s) .lt))
  | "seq", [a, b] => let a ← dec a s; meth a W.isCtx (go obj (ctxCompare_ W a (← dec b s) .eq))
  | "sne", [a, b] => let a ← dec a s; meth a W.isCtx (go obj (ctxCompare_ W a (← dec b s) .ne))
  | "run", [c, a, k] => let c ← dec c s; meth c W.isCtx (do go obj (run_ W c (← vals a) (← kws k)))
  | "enter", [c] => go unit (enter_ W (← dec c s))
  | "exit", [c] => go unit (exit_ W (← dec c s))
  | "watch", [k] => return addW W (← k.getNat?) s
  | "unwatch", [i] => match (← i.getStr?).toInt? with | some i => return clearW W i s | none => .error "int"
  | "thread", [f] =>
    let old := s.2.th
    let s := body (← f.getNat?) (s.1, { s.2 with th := ⟨s.2.threads + 1, none, 1⟩, threads := s.2.threads + 1 })
    return (arr ["n"], (s.1, { s.2 with th := old }))
  | _, _ => .error s!"op {name}"
def typeName (c : Case2) : V → String
  | .none => "NoneType" | .i _ => "int" | .s _ => "str" | .k n => if (c.key n).2.2 then "Name" else "Obj" | .v _ _ => "_contextvars.ContextVar" | .c _ => "_contextvars.Context"
  | .t _ => "_contextvars.Token" | .miss => "Token.MISSING" | _ => "?"
def opName (j : Json) : String := match j.getArrVal? 0 with | .ok (.str n) => n | _ => "?"
def bodyOf (W : World V X T) (deeper : Nat → T → T) (ops : List Json) (s : T) : T := ops.foldl (fun s j => match one W deeper j s with
  | .ok (r, s) => emit (opName j) r s
  | .error e => (s.1, { s.2 with out := s.2.out.push (.str s!"error {e}") })) s
/-- The functions of the case: the operations, and the value or the exception at the end -/
abbrev Funs := Array (List Json × Json)
/-- The world whose calls go n levels deep -/
def level (c : Case2) (fs : Funs) : Nat → World V X T × (Nat → T → T)
  | 0 => (world c (fun _ _ _ s => (.error (.py "deep" ""), s)) (fun _ s => (.ok "deep", s)) (fun a b s => (.ok (a = b), s)), fun _ s => s)
  | n + 1 =>
    let (W0, deeper) := level c fs n
    let W := world c (fun f a kw s => match f with
        | .f i =>
          let (ops, e) := fs.getD i ([], .null)
          let (l, s) := encAll a s
          let (k, s) := kw.foldl (fun (r, s) (k, v) => let (j, s) := enc v s; (r ++ [arr [.str k, j]], s)) (([] : List Json), s)
          let s := emit "call" (arr [arr l, arr k]) s
          let s := bodyOf W0 deeper ops s
          match e with
          | .str "raise" => (.error (.py "Boom" s!"f{i}"), s)
          | e => match dec e s with | .ok v => (.ok v, s) | .error _ => (.error (.py "deep" "value"), s)
        | _ => (.error (.py "TypeError" s!"'{typeName c f}' object is not callable"), s))
      (fun o s => match (match o with | .v _ _ => varRepr_ W0 o | .t _ => tokRepr_ W0 o | _ => pure "?").run fuel s with
        | some (.ok t, s) => (.ok t, s)
        | some (.error (.out e), s) => (.error e, s)
        | some (.error (.new a b), s) => (.error (.py a b), s)
        | none => (.ok "steps", s))
      fun a b s => match (ctxCompare_ W0 a b .eq).run fuel s with
        | some (.ok r, s) => (.ok (r = .b true), s)
        | some (.error (.out e), s) => (.error e, s)
        | _ => (.error (.py "steps" ""), s)
    (W, fun i s => bodyOf W0 deeper (fs.getD i ([], .null)).1 s)
def go (j : Json) : Except String Json := do
  let nats (k : String) : Except String (Array Nat) := do (← (← j.getObjVal? k).getArr?).mapM (·.getNat?)
  let int (j : Json) : Except String Int := do match (← j.getStr?).toInt? with | some v => return v | none => .error "int"
  let big (k : String) : Except String (Array Nat) := do (← (← j.getObjVal? k).getArr?).mapM fun j => do return (← int j).toNat
  let keys ← (← (← j.getObjVal? "keys").getArr?).mapM fun k => do match (← k.getArr?).toList with | [h, c, e] => return (← int h, ← int c, ← e.getBool?) | _ => .error "key"
  let pairs (k : String) : Except String (List (String × String)) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun p => do match (← p.getArr?).toList with | [a, b] => return (← a.getStr?, ← b.getStr?) | _ => .error "pair"
  let c : Case2 := { keys, bad := (← nats "bad").toList, hNone := 0, strs := ← (← pairs "hashes").mapM fun (a, b) => do return (a, ← int (.str b)), addrV := ← big "addrv", addrT := ← big "addrt", reprs := ← pairs "reprs" }
  let fs ← (← (← j.getObjVal? "funs").getArr?).mapM fun f => do match (← f.getArr?).toList with | [o, e] => return ((← o.getArr?).toList, e) | _ => .error "fun"
  let (_, run) := level c fs (fs.size + 60)
  let s := run 0 ({}, {})
  return Json.mkObj [("ok", .arr s.2.out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Cvar.Diff
