import PyLean.DiffCore
import PyLean.CoreLibs.Sau.Model

/-! Difftest of Sau, difftest/corelibs_sau.py: an object is its name, and the hooks do what the case tells. -/

namespace PyLean.CoreLibs.Sau.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev J := Except String
abbrev X := St String Nat (Array String)
/-- What a hook of C gives and sets; whether a hook of Python has `__cantrace__`; both: the hooks that it adds -/
structure Spec where
  r : Int := 0
  can : String := "none"
  truth : Bool := false
  canErr : Option String := none
  exc : Option String := none
  addc : Option Nat := none
  addpy : Option Nat := none
  deriving Inhabited
def opt {A : Type} (f : Json → J A) (j : Json) : J (Option A) := match j with | .null => pure none | j => some <$> f j
def X.say (s : X) (t : String) : X := { s with out := s.out.push t }
def Spec.add (p : Spec) (s : X) : X :=
  let s := match p.addc with | some k => { s with chooks := s.chooks ++ [k] } | none => s
  match p.addpy with | some k => { s with hooks := some (s.hooks.getD [] ++ [s!"H{k}"]) } | none => s
def handler : Handler := fun fn j => some do
  let o (k : String) : J Json := j.getObjVal? k
  let b (k : String) : J Bool := do (← o k).getBool?
  let nats (j : Json) : J (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
  let cspecs ← (← (← o "cspecs").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return ({ r := ← a[0]!.getInt?, exc := ← opt (·.getStr?) a[1]!, addc := ← opt (·.getNat?) a[2]!, addpy := ← opt (·.getNat?) a[3]! } : Spec)
  let pspecs ← (← (← o "pspecs").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    let c ← a[0]!.getArr?
    return ({ can := ← c[0]!.getStr?, truth := (c[1]!.getBool?).toOption.getD false, canErr := ← opt (·.getStr?) c[2]!, exc := ← opt (·.getStr?) a[1]!, addc := ← opt (·.getNat?) a[2]!, addpy := ← opt (·.getNat?) a[3]! } : Spec)
  let event ← nats (← o "event")
  let bad ← opt (·.getStr?) (← o "bad")
  let object ← opt (·.getStr?) (← o "object")
  let typ ← (← o "type").getStr?
  let p (h : String) : Spec := pspecs[(String.ofList (h.toList.drop 1)).toNat!]!
  let cls (e : String) : String := String.ofList (((e.toList.dropWhile (· ≠ ':')).drop 1))
  let W : World String Nat (Option String × Nat) (Array String) := {
    nothing := "None"
    isTuple := fun o => o.startsWith "("
    isRuntimeError := fun e => ["RuntimeError", "RecursionError", "MyRuntime"].contains (cls e)
    isException := fun e => !["KeyboardInterrupt", "SystemExit", "MyBase"].contains (cls e)
    isStopIteration := fun e => cls e = "StopIteration"
    noargs := (none, 0)
    one := fun o => (some o, 0)
    build := fun f v s => match f, v.1 with
      | [79], some o => (some o, s)
      | [79], none => (none, { s with exc := some "SystemError: NULL object passed to Py_BuildValue" })
      | [105], _ => (some "7", s)
      | [40, 79, 41], some o => (some s!"({o},)", s)
      | [79, 105], some o => (some s!"({o}, 7)", s)
      | _, _ => (none, s)
    empty := fun s => (some "()", s)
    pack := fun o s => (some s!"({o},)", s)
    chook := fun h e a s =>
      let q := cspecs[h]!
      let s := q.add (X.say s s!"C{h} {e} {a} {s.tracing}")
      (q.r, match q.exc with | some e => { s with exc := some e } | none => s)
    str := fun e s => match (if e = event then bad else none) with
      -- Making the UnicodeDecodeError is a call, and with an exception set its answer is refused (_Py_CheckFunctionResult()).
      | some t => (none, { s with exc := some (if s.exc.isSome then "SystemError: <class 'UnicodeDecodeError'> returned a result with an exception set" else t) })
      | none => (some (toString (((String.fromUTF8? ⟨(e.map UInt8.ofNat).toArray⟩).getD "").toList.map Char.toNat)), s)
    cantrace := fun h s =>
      let q := p h
      let s := X.say s s!"can{String.ofList (h.toList.drop 1)} {s.tracing}"
      match q.can with
      | "none" => (0, none, s)
      | "error" => (-1, none, { s with exc := q.canErr })
      | "bool" => (1, some (if q.truth then "True" else "False"), s)
      | _ => (1, some h, s)
    isTrue := fun o s => if o = "True" then (1, s) else if o = "False" then (0, s) else
      let q := p o
      let s := X.say s s!"truth {s.tracing}"
      match q.canErr with
      | some e => (-1, { s with exc := some e })
      | none => (if q.truth then 1 else 0, s)
    call := fun h n a s =>
      let q := p h
      let s := q.add (X.say s s!"{h} {n} {a} {s.tracing}")
      match q.exc with
      | some e => (none, { s with exc := some e })
      | none => (some "answer", s)
    typeError := fun t _ s => { s with exc := some s!"TypeError: {String.ofList t}{typ}" }
    stderr := fun t s => X.say s s!"stderr {String.ofList t}"
    malloc := fun s => (true, s)
    noMemory := fun s => s
    newList := fun s => (true, s)
    append := fun _ s => (true, s) }
  let pending ← opt (·.getStr?) (← o "pending")
  let verbose ← (← o "verbose").getInt?
  let chooks ← nats (← o "chooks")
  let hooks ← opt nats (← o "hooks")
  let s : X := ⟨pending, ← b "thread", ← b "init", ← b "final", verbose, 0, chooks, hooks.map fun l => l.map fun k => s!"H{k}", #[]⟩
  let fin (r : String) (s : X) : Json := Json.mkObj [("ok", .arr (([r, s.exc.getD "-", " ".intercalate (s.chooks.map fun k => s!"C{k}"), (s.hooks.map fun l => " ".intercalate l).getD "NULL", toString s.tracing] ++ s.out.toList).toArray.map .str))]
  let num (r : Option (Int × X)) : J Json := match r with | some (r, s) => pure (fin (toString r) s) | none => throw "fuel"
  let obj (r : Option (Option String × X)) : J Json := match r with | some (r, s) => pure (fin (r.getD "NULL") s) | none => throw "fuel"
  let fmt ← (← o "fmt").getNat?
  let format : Option (List Nat) := [none, some [], some [79], some [105], some [40, 79, 41], some [79, 105], some [79]][fmt]!
  let va : Option String × Nat := if fmt = 6 then (none, 0) else (object, 0)
  let ts ← b "ts"
  let n := 60
  match fn with
  | "should" => return fin (if should_ (if ts then some s else none) then "1" else "0") s
  | "tstate" => num (tstate_ W n ts event format va s)
  | "audit" => num (audit_ W n ts event format va s)
  | "publicAudit" => num (publicAudit_ W n event format va s)
  | "auditTuple" => num (auditTuple_ W n event object s)
  | "clear" => match clear_ W n ts s with | some s => return fin "-" s | none => throw "fuel"
  | "insert" => return fin "-" { s with chooks := insert_ s.chooks 90 }
  | "addC" => num (addC_ W n 90 s)
  | "addPy" => obj (addPy_ W n (object.getD "?") s)
  | "sysAudit" => obj (sysAudit_ W n event (object.getD "()") s)
  | _ => throw "?"
end PyLean.CoreLibs.Sau.Diff
