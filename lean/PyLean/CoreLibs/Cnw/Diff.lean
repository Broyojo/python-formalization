import PyLean.DiffCore
import PyLean.CoreLibs.Cnw.Model
import PyLean.CoreLibs.Lct.Model

/-! Difftest of Cmk and Cnw, difftest/corelibs_cmk.py: the functions put together, as they call each other. -/

namespace PyLean.CoreLibs.Cnw.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St Sort_)
abbrev J := Except String
/-- An object that goes in: its sort, its text or the name of its type, its bytes, its items -/
structure Info where
  sort : String
  text : String := ""
  bytes : List Nat := []
  items : List (Option String) := []
/-- The str that stand for texts; the frozensets that were made; what the hooks were told; the number of the next new object -/
structure X where
  next : Nat := 0
  canon : List (String × String) := []
  sets : List (String × List String) := []
  log : Array String := #[]
abbrev S := St String X
structure Env where
  objs : List (String × Info)
  caches : Array Nat
  ranges : Bool
  special : Bool
  refuse : Bool
  auditfail : Bool
  own : Bool
  name : Except Err T := .ok []
  file : T := []
def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def unhex : List Char → List Nat
  | a :: b :: l => (16 * digit a + digit b) :: unhex l
  | _ => []
def hexd (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
def hex (l : List Nat) : String := String.ofList (l.flatMap fun n => [hexd (n / 16), hexd (n % 16)])
def comma : List String → String := ",".intercalate
partial def rend (s : S) (o : String) : String :=
  if o.startsWith "#t" then "(" ++ comma ((s.tup o).map fun v => (v.map (rend s)).getD "NULL") ++ ")" else if o.startsWith "#b" then "b:" ++ hex (s.byt o) else o
def fields (s : S) (own : Bool) (c : Code String) : String :=
  let o := [c.consts, c.names, c.exctable, c.lnames, c.lkinds, c.filename, c.name, c.qualname, c.linetable].map (rend s)
  let n := [c.flags, c.argcount, c.posonly, c.kwonly, c.stacksize, c.firstlineno, c.nlocalsplus, c.framesize, c.nlocals, c.ncellvars, c.nfreevars, c.firsttraceable, c.version, if c.extras then 1 else 0].map toString
  let u := c.units.filter (·.2 < 1000)
  let q := c.units.filter (·.2 ≥ 1000)
  " ".intercalate o ++ " | " ++ " ".intercalate n ++ if own then " | " ++ hex (u.flatMap fun (a, b) => [a, b]) ++ " quicken " ++ " ".intercalate (q.map fun u => toString u.1) else ""
def info (E : Env) (o : String) : Info := (E.objs.lookup o).getD (if o.startsWith "s:" then { sort := "str", text := String.ofList (o.toList.drop 2) } else if o.startsWith "#t" ∨ o = "()" then { sort := "tuple" } else if o.startsWith "#b" ∨ o = "b:" then { sort := "bytes" } else if o.startsWith "{" then { sort := "frozen" } else { sort := "?" })
def intern (E : Env) (o : String) (x : X) : String × X :=
  let i := info E o
  if i.sort ≠ "str" then (o, x) else match x.canon.lookup i.text with
  | some c => (c, x)
  | none => (o, { x with canon := (i.text, o) :: x.canon })
def namesW (E : Env) : Cin.World String X where
  sort o := match (info E o).sort with | "str" => .exact | "sub" => .sub | _ => .other
  typeName o := cs (match (info E o).sort with | "tuple" => "tuple" | "bytes" => "bytes" | _ => (info E o).text)
  newTuple n x := if n = 0 then (some "()", x) else (some s!"#t{x.next}", { x with next := x.next + 1 })
  copy o x := let t := (info E o).text; (some (if t.length < 2 then (x.canon.lookup t).getD ("s:" ++ t) else "s:" ++ t), x)
  intern := intern E
def mem (l : List Nat) : Lct.Mem := fun i => if 0 ≤ i then l.getD i.toNat 0 else 0
def W1 (E : Env) : Cmk.World String X where
  sort o := match (info E o).sort with | "str" => .str | "tuple" => .tuple | "frozen" => .frozen | _ => .other
  text o := cs (info E o).text
  intern := intern E
  toTuple o x := let l := match x.sets.lookup o with | some l => l | none => (info E o).items.filterMap id
    if l = [] then (.ok ("()", []), x) else (.ok (s!"#t{x.next}", l), { x with next := x.next + 1 })
  newSet _ l x := let l := l.filterMap id; let o := "{" ++ comma ((l.map (rend ⟨fun t => (info E t).items, fun _ => [], fun _ => none, 0, x⟩)).mergeSort fun a b => decide (a ≤ b)) ++ "}"; (.ok o, { x with sets := (o, l) :: x.sets })
  strings t s := let r := Cin.strings_ (namesW E) (s.tup t) s.out; (r.1, { s with tup := Cln.put s.tup t r.2.1, out := r.2.2 })
  ranges _ := E.ranges
  special _ := E.special
  removeColumns t s := let l := s.byt t; let r := Lct.removeColumns_ (mem l) (l.length + 9) l.length
    let o := if r = [] then "b:" else s!"#b{s.out.next}"; (.ok o, { s with byt := Cln.put s.byt o r, out := { s.out with next := s.out.next + 1 } })
  newCode _ x := (if E.refuse then none else some "co", x)
  quicken u n on f := u ++ [(n, 1000), (if on then 1 else 0, 1000), (f.toNat, 1000)]
  notify e co s := { s with out := { s.out with log := s.out.log.push ((match e with | .create => "watch 0 " | .destroy => "watch 1 ") ++ ((s.code co).map (fields s E.own)).getD "?") } }
  emptyTuple x := (some "()", x)
  fromString _ x := (E.name.map fun t => match x.canon.lookup (String.ofList t) with | some c => if t.length < 2 then c else "s:" ++ String.ofList t | none => "s:" ++ String.ofList t, x)
  decodeFS _ x := (.ok (let t := E.file; match x.canon.lookup (String.ofList t) with | some c => if t.length < 2 then c else "s:" ++ String.ofList t | none => "s:" ++ String.ofList t), x)
  newBytes l x := (some (if l = [] then "b:" else s!"#b{x.next}"), { x with next := x.next + 1 })
  noBytes := "b:"
def conOf (c : Con (Option String)) : Option (Con String) := do
  return { filename := ← c.filename, name := ← c.name, qualname := ← c.qualname, flags := c.flags, code := ← c.code, firstlineno := c.firstlineno, linetable := ← c.linetable, consts := ← c.consts, names := ← c.names, lnames := ← c.lnames, lkinds := ← c.lkinds, argcount := c.argcount, posonly := c.posonly, kwonly := c.kwonly, stacksize := c.stacksize, exctable := ← c.exctable }
def isT (E : Env) (o : String) : Bool := ["tuple", "tsub"].contains (info E o).sort
def isB (E : Env) (o : String) : Bool := (info E o).sort = "bytes"
def tpName (E : Env) (o : String) : T := match (info E o).sort with | "str" => cs "str" | "sub" => cs "Sub" | _ => (namesW E).typeName o
def isS (E : Env) (o : String) : Bool := ["str", "sub"].contains (info E o).sort
def file : T := cs "Objects/codeobject.c"
def W2 (E : Env) (self : Option (Code String)) (code : String) : World String X where
  isTuple := isT E
  isBytes := isB E
  caches n := E.caches.getD n 0
  same a b := isS E a && isS E b && (info E a).text == (info E b).text
  unlike a b := if isS E a && isS E b then none else some ("TypeError", cs "Can't compare " ++ (tpName E a).take 100 ++ cs " and " ++ (tpName E b).take 100)
  newTuple := (namesW E).newTuple
  newBytes n x := (some (if n = 0 then "b:" else s!"#b{x.next}"), { x with next := x.next + 1 })
  cutTuple _ o _ x := (.ok o, x)
  cutBytes _ o _ x := (.ok o, x)
  validate _ c s :=
    let slot {A : Type} (f : String → Bool) (g : String → A) (o : Option String) : Cin.Slot A := match o with | none => .null | some o => if f o then .good (g o) else .wrong
    Cin.validate_ file { argcount := c.argcount, posonly := c.posonly, kwonly := c.kwonly, stacksize := c.stacksize, flags := c.flags, code := slot (isB E) (fun o => ((s.byt o).length, true)) c.code, consts := slot (isT E) (fun _ => ()) c.consts, names := slot (isT E) (fun _ => ()) c.names, lnames := slot (isT E) (fun o => (s.tup o).length) c.lnames, lkinds := slot (isB E) s.byt c.lkinds, name := slot (isS E) (fun _ => ()) c.name, qualname := slot (isS E) (fun _ => ()) c.qualname, filename := slot (isS E) (fun _ => ()) c.filename, linetable := slot (isB E) (fun _ => ()) c.linetable, exctable := slot (isB E) (fun _ => ()) c.exctable }
  new exc c s := (conOf c).bind fun c => Cmk.new_ (match exc with | none => W1 E | some e => { W1 E with toTuple := fun _ x => (.error e, x) }) 30 c s
  audit e l s := (if E.auditfail then .error ("Refused", cs "audit") else .ok (), { s with out := { s.out with log := s.out.log.push ("audit " ++ (if e = cs "code.__new__" then "" else "? ") ++ " ".intercalate (l.map fun | .obj o => (o.map (rend s)).getD "NULL" | .int n => toString n)) } })
  copy t s := match Cin.names_ (namesW E) ((s.tup t).filterMap id) s.out with
    | (.error e, x) => (.error e, { s with out := x })
    | (.ok (t, l), x) => (.ok t, { s with tup := Cln.put s.tup t (l.map some), out := x })
  getCode _ s := (.ok code, s)
  localNames _ kind num s := match self with
    | none => (.error ("?", []), s)
    | some c =>
      let co : Cln.Co String := { names := (s.tup c.lnames).filterMap id, kinds := s.byt c.lkinds, nlocalsplus := c.nlocalsplus, nlocals := c.nlocals, ncellvars := c.ncellvars, nfreevars := c.nfreevars, cached := none }
      let r := Cln.names_ (S := X) ⟨fun x => (true, x), (namesW E).newTuple⟩ kind num ⟨co, s.tup, s.out⟩
      (r.1, { s with tup := r.2.tuples, out := r.2.out })

def parseInfo (j : Json) : J (String × Info) := do
  let a ← j.getArr?
  let l ← a[0]!.getStr?
  let k ← a[1]!.getStr?
  match a[2]! with
  | .str t => return (l, if k = "bytes" then { sort := k, bytes := unhex t.toList } else { sort := k, text := t })
  | x => return (l, { sort := k, text := if k = "tsub" then "TSub" else "", items := ← (← x.getArr?).toList.mapM fun | .null => pure none | y => some <$> y.getStr? })
def strs (j : Json) (k : String) : J (Array (Option String)) := do (← (← j.getObjVal? k).getArr?).mapM fun | .null => pure none | y => some <$> y.getStr?
def nums (j : Json) (k : String) : J (Array (Option Int)) := do (← (← j.getObjVal? k).getArr?).mapM fun | .null => pure none | y => some <$> y.getInt?
def go (fn : String) (j : Json) : J Json := do
  let bool (k : String) : J Bool := do (← j.getObjVal? k).getBool?
  let objs ← (← (← j.getObjVal? "objs").getArr?).toList.mapM parseInfo
  let canon ← (← (← j.getObjVal? "canon").getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← a[1]!.getStr?)
  let mut E : Env := { objs := objs, caches := ← (← (← j.getObjVal? "caches").getArr?).mapM (·.getNat?), ranges := ← bool "ranges", special := ← bool "special", refuse := ← bool "refuse", auditfail := ← bool "auditfail", own := fn = "make" }
  let m := Std.HashMap.ofList objs
  let s : S := { tup := fun o => ((m.get? o).map (·.items)).getD [], byt := fun o => ((m.get? o).map (·.bytes)).getD [], code := fun _ => none, version := (getNat j "version").toOption.getD 0, out := { canon := canon } }
  let after (s : S) : String := " ".intercalate ((objs.filter fun (_, i) => i.sort = "tuple" ∨ i.sort = "tsub").map fun (l, _) => l ++ "=(" ++ comma ((s.tup l).map fun v => (v.map (rend s)).getD "NULL") ++ ")")
  let err (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
  let done (r : Option (Except Err String × S)) : Json := match r with
    | none => Json.mkObj [("ok", "no answer")]
    | some (r, s) => Json.mkObj [("ok", .arr (((#[match r with | .ok _ => "ok" | .error e => err e] ++ s.out.log) ++ #[s!"next {s.version}", after s]).map .str))]
  if fn = "consts" then
    let m ← (← j.getObjVal? "m").getInt?
    match Cmk.consts_ (W1 E) 30 (← getStr j "t") (if m < 0 then none else some (m = 1)) s with
    | none => return Json.mkObj [("ok", "no answer")]
    | some (r, m', s) => return Json.mkObj [("ok", .arr #[.str (match r with | .ok _ => toString (match m' with | none => m | some b => if b then 1 else 0) | .error e => err e), .str (after s)])]
  if fn = "empty" then
    let n ← (← j.getObjVal? "name").getArr?
    let t ← n[1]!.getStr?
    E := { E with name := if n[0]! == .str "ok" then .ok (cs t) else .error ("UnicodeDecodeError", cs t), file := cs (← getStr j "file") }
    return done (Cmk.empty_ (W1 E) 30 [1] [2] (← (← j.getObjVal? "line").getInt?) s)
  let a ← strs j "args"
  let n ← nums j "ints"
  let i (k : Nat) : Int := (n[k]!).getD 0
  let o (k : Nat) : Option String := a[k]!
  match fn with
  | "make" =>
    let g (k : Nat) : String := (o k).getD "?"
    return done (Cmk.new_ (W1 E) 30 { flags := i 0, firstlineno := i 1, argcount := i 2, posonly := i 3, kwonly := i 4, stacksize := i 5, filename := g 0, name := g 1, qualname := g 2, code := g 3, linetable := g 4, consts := g 5, names := g 6, lnames := g 7, lkinds := g 8, exctable := g 9 } s)
  | "replace" =>
    let self ← j.getObjVal? "self"
    let fo := (← strs self "objs").map (·.getD "?")
    let fn := (← nums self "ints").map (·.getD 0)
    let co : Code String := { consts := fo[0]!, names := fo[1]!, exctable := fo[2]!, lnames := fo[3]!, lkinds := fo[4]!, filename := fo[5]!, name := fo[6]!, qualname := fo[7]!, linetable := fo[8]!, flags := fn[0]!, argcount := fn[1]!, posonly := fn[2]!, kwonly := fn[3]!, stacksize := fn[4]!, firstlineno := fn[5]!, nlocalsplus := fn[6]!.toNat, framesize := fn[7]!, nlocals := fn[8]!.toNat, ncellvars := fn[9]!.toNat, nfreevars := fn[10]!.toNat, firsttraceable := 0, version := 0, extras := true, units := [] }
    return done (replace_ (W2 E (some co) (← getStr self "code")) file "self" co { argcount := n[0]!, posonly := n[1]!, kwonly := n[2]!, nlocals := n[3]!, stacksize := n[4]!, flags := n[5]!, firstlineno := n[6]!, code := o 0, consts := o 1, names := o 2, varnames := o 3, freevars := o 4, cellvars := o 5, filename := o 6, name := o 7, qualname := o 8, linetable := o 9, exctable := o 10 } s)
  | _ =>
    let args : Args String := { argcount := i 0, posonly := i 1, kwonly := i 2, nlocals := i 3, stacksize := i 4, flags := i 5, firstlineno := i 6, code := o 0, consts := o 1, names := o 2, varnames := o 3, freevars := o 4, cellvars := o 5, filename := o 6, name := o 7, qualname := o 8, linetable := o 9, exctable := o 10 }
    let W := W2 E none ""
    return done (match fn with | "pos" => pos_ W file args s | "plain" => plain_ W file args s | _ => init_ W file args s)
def handler : Handler := fun fn j => some (go fn j)
end PyLean.CoreLibs.Cnw.Diff
