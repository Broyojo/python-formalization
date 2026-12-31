import PyLean.DiffCore
import PyLean.CoreLibs.Mnw.Model
import PyLean.CoreLibs.Slt.Diff

/-! Difftest of Mnw, difftest/corelibs_mnw.py. An object is a word: N the name of the spec, s:t a str with the text t, M a module that is there before, X an object that is no module, m0, m1, ... the modules that are made. A pointer is the number that the test has for it: 1000 + k a create function, 1100 m_exec, 1200 m_traverse, 1300 m_clear, 1400 m_free, 2000 a string, 3000 a table of functions, 4000 a PyABIInfo, 5000 a definition, 6000 an array of PySlot, 7000 one of PyModuleDef_Slot. The slots are read by the iterator of Slt. -/

namespace PyLean.CoreLibs.Mnw.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (Exc T cs)
open PyLean.CoreLibs.Gta.Diff (orNull)

abbrev O := String
abbrev J := Except String
structure Out where
  log : List String := []
  strict : Bool := false
  made : Nat := 0
  ctx : Nat := 0
  /-- the entries of a dict -/
  dicts : List (O × List (String × O)) := []
  types : List (O × O) := []
abbrev R := St O Out
structure Case where
  defs : List Def
  arrays : Array (Array Slt.Raw)
  /-- of each C function: the answer, `NULL` for none, and its exception -/
  creates : List (O × Option Nat)
  numbers : List Int
  spec : List String
  /-- the exception of a store into X, and how many stores go well before -/
  xset : Option Nat × Nat
  world : List Bool

def note (t : String) (s : R) : R := { s with out := { s.out with log := s.out.log ++ [t] } }
def raised (k : Nat) : Exc O := .out s!"E{k}"
def strings : List String := ["doc", "é", "\ufffd", "p.doc", "", "a%sb"]
def str (p : Nat) : String := strings.getD (p - 2000) ""
def undecodable : Exc O := .msg "UnicodeDecodeError" (cs "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte")
def decoded (p : Nat) : Except (Exc O) O := if p = 2002 then .error undecodable else .ok ("s:" ++ str p)
def tables : List (List (String × Bool)) := [[], [("f", true)], [("f", true), ("g", true)], [("f", true), ("c", false), ("g", true)]]
def isMod (o : O) : Bool := o = "M" || o.startsWith "m"
def store (c : Case) (m : O) (name : String) (v : O) (s : R) : Except (Exc O) Unit × R :=
  if isMod m then
    let d := "d:" ++ m
    let l := (s.out.dicts.lookup d).getD []
    let l := if l.any (·.1 = name) then l.map fun p => if p.1 = name then (name, v) else p else l ++ [(name, v)]
    (.ok (), { s with out := { s.out with dicts := (d, l) :: s.out.dicts.filter (·.1 ≠ d) } })
  else if m = "None" then (.error (.msg "AttributeError" (cs (if name = "__doc__" then "'NoneType' object attribute '__doc__' is read-only" else s!"'NoneType' object has no attribute '{name}' and no __dict__ for setting new attributes"))), s)
  else
    let n := (s.out.log.filter (·.startsWith "set ")).length
    let s := note s!"set {m} {name} {v}" s
    match c.xset with
    | (some k, after) => if n ≥ after then (.error (raised k), s) else (.ok (), s)
    | (none, _) => (.ok (), s)
def add (c : Case) (m n : O) : List (String × Bool) → R → Except (Exc O) Unit × R
  | [], s => (.ok (), s)
  | (_, false) :: _, s => (.error (.msg "ValueError" (cs "module functions cannot set METH_CLASS or METH_STATIC")), s)
  | (f, true) :: l, s => match store c m f s!"F({f},{m},{n})" s with
    | (.error e, s) => (.error e, s)
    | (.ok _, s) => add c m n l s
def warned (cls : String) (t : T) (s : R) : Except (Exc O) Unit × R := if s.out.strict then (.error (.msg cls t), s) else (.ok (), note s!"{cls}: {String.ofList t}" s)

def addrOf (v : Nat) : Nat := if 6000 ≤ v ∧ v < 6006 then Slt.Diff.addr (v - 6000) else if 7000 ≤ v ∧ v < 7006 then Slt.Diff.addr (v - 7000 + 6) else v
def pointer (a : Nat) : Nat := if a < Slt.Diff.base then a else let k := (a - Slt.Diff.base) / 2 ^ 20; if k < 6 then 6000 + k else 7000 + k - 6
def steps (c : Case) (name : T) : Nat → Slt.It → List (Op O Out (Nat × Nat))
  | 0, _ => []
  | n + 1, it =>
    let SW := Slt.Diff.world c.arrays
    match Slt.next_ SW 100000 it {} with
    | none => []
    | some (r, _) =>
      if r.more = false then [] else
      let op : Op O Out (Nat × Nat) := fun s => match Slt.next_ SW 100000 it { strict := s.out.strict } with
        | some (r, o) =>
          let s := o.log.foldl (fun s t => note t s) s
          match r.exc with
          | some (.msg c t) => (.error (.msg c t), s)
          | some _ => (.error (.out "?"), s)
          | none => (.ok (r.it.id, pointer r.it.val), s)
        | none => (.error (.out "rounds"), s)
      if r.exc.isSome then [op] else op :: steps c name n r.it
def world (c : Case) : World O Out where
  isModule := isMod
  moduleType := "module"
  defs p := c.defs.getD (p - 5000) {}
  initialized := c.world.getD 3 true
  isMain := c.world.getD 0 true
  ownGil := c.world.getD 1 true
  text p := cs (str p)
  fromString p s := (decoded p, s)
  getName _ s := let s := note "name" s; match c.spec with
    | ["raise", k] => (.error (raised k.toNat!), s)
    | ["missing"] => (.error (.msg "AttributeError" (cs "'Spec' object has no attribute 'name'")), s)
    | ["str", ""] => (.ok "s:", s)
    | _ => (.ok "N", s)
  asUTF8 _ := match c.spec with
    | ["str", t] => .ok ((cs t).takeWhile (· ≠ '\x00'))
    | ["sub", t] => .ok ((cs t).takeWhile (· ≠ '\x00'))
    | ["sur", t] => .error (.msg "UnicodeEncodeError" (cs s!"'utf-8' codec can't encode character '\\udc80' in position {t.length}: surrogates not allowed"))
    | _ => .error (.msg "TypeError" (cs "bad argument type for built-in operation"))
  checkApi n v s := if v = 1013 ∨ v = 3 then (.ok (), s) else
    warned "RuntimeWarning" (cs "Python C API version mismatch for module " ++ Mdf.cutUtf8 100 n ++ cs ": This Python has API version 1013, module " ++ Mdf.cutUtf8 100 n ++ cs " has version " ++ int v ++ cs ".") s
  steps src name :=
    let it : Slt.It := ⟨List.replicate 5 ⟨0, .type⟩, 0, 0, [0, 0, 0, 0], .type, false, false, none, 0, 0, 0, 0⟩
    let it := match src with
      | .array p => Slt.initSlots_ it (addrOf p) .mod
      | .legacy d => Slt.initLegacy_ it (addrOf (c.defs.getD (d - 5000) {}).slots) .mod
    steps c name 60 { it with name := some name }
  abi p n s := match p - 4000 with
    | 2 => (.error (.msg "ImportError" (n ++ cs ": PyABIInfo version too high")), s)
    | 3 => (.error (.msg "ImportError" (n ++ cs ": cannot use both internal and stable ABI")), s)
    | _ => (.ok (), s)
  subinterp n s := if c.world.getD 2 true then (.ok (), s) else (.error (.msg "ImportError" (cs "module " ++ n ++ cs " does not support loading in subinterpreters")), s)
  create f spec d s :=
    let (v, e) := c.creates.getD (f - 1000) ("NULL", none)
    ((if v = "NULL" then none else some v, e.map raised), note s!"create {f - 1000} {spec} {d}" s)
  resolve p s := if s.out.ctx ≠ 0 ∧ (str s.out.ctx).splitOn "." ≠ [str s.out.ctx] ∧ ((str s.out.ctx).splitOn ".").getLastD "" = str p then (s.out.ctx, { s with out := { s.out with ctx := 0 } }) else (p, s)
  alloc mt s := let m := s!"m{s.out.made}"; (.ok m, { s with out := { s.out with made := s.out.made + 1, types := (m, mt) :: s.out.types } })
  newDict s := (.ok s!"d:m{s.out.made - 1}", s)
  initDict m d n s :=
    let s : R := { s with out := { s.out with dicts := (d, [("__name__", n), ("__doc__", "None"), ("__package__", "None"), ("__loader__", "None"), ("__spec__", "None")]) :: s.out.dicts } }
    (.ok (), if c.spec.head? = some "sub" ∧ n = "N" then s else s.on m fun r => { r with name := some n })
  enough n := n < 2 ^ 40
  addMethods m n t s := add c m n (tables.getD (t - 3000) []) s
  addFunctions m t s := add c m ((((s.out.dicts.lookup ("d:" ++ m)).getD []).lookup "__name__").getD "?") (tables.getD (t - 3000) []) s
  setDoc m p s := match decoded p with | .error e => (.error e, s) | .ok v => store c m "__doc__" v s
  isLazy v := v = "lazy"
  visit d s := (c.numbers.getD 4 0, note s!"visit {d}" s)
  traverse f m s := (c.numbers.getD (f - 1200) 0, note s!"traverse {f - 1200} {m}" s)
  freeFn f m s := note s!"free {f - 1400} {m} {s.tracked m} {(s.mods m).weak}" s
  destroy n s := note s!"# destroy {(n.drop 2).toString}" s
  clearWeak m s := if (s.mods m).weak = 0 then s else (note "weakref" s).on m fun r => { r with weak := 0 }

def sErr : Err O → String
  | .plain e => "raise " ++ one e
  | .caused e c => s!"raise {one e} from {one c}"
where one : Exc O → String | .out e => e | .msg c t => s!"{c}: {String.ofList t}" | .key k => k
def bit (b : Bool) : Nat := if b then 1 else 0
def sMod (s : R) (m : O) : String :=
  let r := s.mods m
  let d := r.dict.getD "NULL"
  s!"[{", ".intercalate (((s.out.dicts.lookup d).getD []).map fun p => p.1 ++ "=" ++ p.2)}] {match r.state with | none => "NULL" | some l => toString l} {r.size} {r.traverse} {r.clear} {r.free} {r.exec} {r.token} {bit r.tokenIsDef} {r.name.getD "NULL"} {bit ((s.tag d).testBit 2)} {bit (s.tracked m)}"
def answer (s : R) (o : O) : String := if o.startsWith "m" then s!"new {(s.out.types.lookup o).getD "?"} {(sMod s o).replace s!",{o}," ",m,"}" else o

def nat (j : Json) : J Nat := j.getNat?
def natS (j : Json) : J Nat := do match (← j.getStr?).toNat? with | some n => return n | none => throw "nat"
def intS (j : Json) : J Int := do match (← j.getStr?).toInt? with | some n => return n | none => throw "int"
def list (j : Json) (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
def modOf (j : Json) : J (Mod O) := do match ← j.getArr? with
  | #[st, size, t, c, f, e, tok, isdef, name, weak] => return { dict := some "d:M", state := ← orNull (fun l => do (← l.getArr?).toList.mapM nat) st, size := ← intS size, traverse := ← nat t, clear := ← nat c, free := ← nat f, exec := ← nat e, token := ← nat tok, tokenIsDef := ← isdef.getBool?, name := ← orNull (·.getStr?) name, weak := ← nat weak }
  | _ => throw "mod"
def go (j : Json) : J Json := do
  let defs ← (← list j "defs").mapM fun d => do match ← d.getArr? with
    | #[a, b, c, d, e, f, g, h, i, r] => return (({ name := ← nat a, doc := ← nat b, size := ← intS c, methods := ← nat d, slots := ← nat e, traverse := ← nat f, clear := ← nat g, free := ← nat h } : Def), ← nat i, ← nat r)
    | _ => throw "def"
  let raws ← (← list j "arrays").mapM fun a => do (← a.getArr?).toList.mapM fun s => do match ← s.getArr? with | #[i, f, v] => return (⟨← nat i, ← nat f, 0, addrOf (← natS v)⟩ : Slt.Raw) | _ => throw "slot"
  let pad := raws ++ List.replicate (6 - raws.length) []
  let xset : Option Nat × Nat ← match ← list j "xset" with | [a, b] => pure (← orNull nat a, ← nat b) | _ => throw "xset"
  let c : Case := {
    defs := defs.map (·.1)
    arrays := ((pad ++ pad).map List.toArray).toArray
    creates := ← (← list j "creates").mapM fun x => do match ← x.getArr? with | #[a, b] => return (← a.getStr?, ← orNull nat b) | _ => throw "create"
    numbers := ← (← list j "numbers").mapM intS
    spec := ← (← list j "spec").mapM (·.getStr?)
    xset := xset
    world := ← (← list j "world").mapM (·.getBool?) }
  let M ← modOf (← j.getObjVal? "M")
  let W := world c
  let mut s : R := { mods := fun o => if o = "M" then M else {}, heads := fun p => let h := (defs.map (·.2)).getD (p - 5000) (0, 0); ⟨h.1, h.2, false⟩, last := 0, tag := fun d => if d = "d:M" then 4 else 0, version := fun _ => 5, tracked := fun o => o = "M", watchers := List.replicate 8 0,
                     out := { dicts := [("d:M", [("__name__", "s:M0"), ("__doc__", "None"), ("__package__", "None"), ("__loader__", "None"), ("__spec__", "None")])] } }
  let mut out := #[]
  for o in ← list j "ops" do
    let p ← nat (← o.getObjVal? "p")
    let v ← intS (← o.getObjVal? "v")
    s := { s with version := fun _ => 5, out := { s.out with log := [], strict := ← (← o.getObjVal? "strict").getBool?, ctx := ← nat (← o.getObjVal? "ctx") } }
    let made (r : Res O Out O) : String × R := match r with | (.ok m, s) => (answer s m, s) | (.error e, s) => (sErr e, s)
    let op ← (← o.getObjVal? "op").getStr?
    let (r, s') := match op with
      | "def" => made (fromDef_ W p "S" v s)
      | "array" => made (fromArray_ W p "S" s)
      | "create2" => made (create2_ W p v s)
      | "init" => let (q, s) := defInit_ p s; (toString q, s)
      | "new" => made (newModule_ W (if v = 0 then "module" else "Sub") s)
      | "traverse" => let (n, s) := traverse_ W "M" s; (toString n, s)
      | "drop" => ("0", dealloc_ W v "M" s)
      | "watch" => let (n, s) := dictWatcher_ W (v = 1) "d1" (if p = 0 then none else some (if p = 1 then "lazy" else "v")) s; (s!"{n} {s.version "d1"} {s.version "d2"}", s)
      | "initwatcher" => let (n, s) := initWatcher_ 9 s; (s!"{n} {s.watchers.map fun f => decide (f = 9)}", { s with watchers := List.replicate 8 0 })
      | _ => ("?", s)
    s := s'
    let shown := if op = "drop" then "" else s!" | {sMod s "M"} | {(List.range defs.length).map fun k => let h := s.heads (5000 + k); s!"{h.index} {h.refs} {bit h.typed}"} {s.last} {s.out.ctx}"
    out := out.push (.str s!"{r} | {s.out.log}{shown}")
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Mnw.Diff
