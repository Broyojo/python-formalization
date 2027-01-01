import PyLean.DiffCore
import PyLean.CoreLibs.Stf.Parse

/-! Difftest of Stf, difftest/corelibs_stf.py: an object is its name, and the case tells what comes of each call. -/

namespace PyLean.CoreLibs.Stf.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev J := Except String
structure X where
  exc : Option String := none
  trace : Func × Option String := (.null, none)
  profile : Func × Option String := (.null, none)
  ftrace : Option String := none
  first : Option String := none
  last : Option String := none
  calls : Nat := 0
  log : Array String := #[]
def num (f : Func) : Nat := match f with | .null => 0 | .trace => 1 | .profile => 2
def nul (o : Option String) : String := o.getD "NULL"
def handler : Handler := fun fn j => some do
  let str (k : String) : J String := do (← j.getObjVal? k).getStr?
  let opt (k : String) : J (Option String) := do let t ← str k; return if t = "NULL" then none else some t
  let arr (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let real ← (← j.getObjVal? "real").getBool?
  let what ← (← j.getObjVal? "what").getNat?
  let fails ← (← arr "fails").mapM fun | .null => pure none | x => some <$> x.getStr?
  let types ← (← arr "types").mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← a[1]!.getStr?, ← a[2]!.getBool?)
  let self ← str "self"
  let answer ← str "answer"
  let ganswer ← str "ganswer"
  let pos ← match ← j.getObjVal? "a" with | .arr a => a.toList.mapM (·.getStr?) | _ => pure []
  let kw ← match ← j.getObjVal? "kw" with | .null => pure none | k => some <$> (← k.getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← a[1]!.getStr?)
  -- A setter: the call is noted, and it fails when the case says so.
  let set (name : String) (f : Func) (o : Option String) (upd : X → X) (x : X) : Int × X :=
    let x := { x with log := x.log.push (if real then name else s!"{name} {num f} {nul o}"), calls := x.calls + 1 }
    match (fails[x.calls - 1]?).getD none with
    | some e => (-1, { x with exc := some e })
    | none => (0, upd x)
  -- With the functions of sys itself the event has the name of the setter for one thread.
  let all (name : String) : String := if real then name else name ++ "All"
  -- The objects are numbers in a table: the arguments by position, then those by name, each a label; then the names, the tuple and the dict.
  let kws := kw.getD []
  let labels := pos ++ kws.map (·.2)
  let n := labels.length
  let tab := .none :: labels.map Parse.str ++ kws.map (fun p => Parse.str p.1) ++ [.tup none ((List.range pos.length).map (· + 1)), .dict none ((List.range kws.length).map fun i => (1 + n + i, 1 + pos.length + i))]
  let W : World String X := {
    nothing := "None"
    text := fun t => s!"'{String.ofList t}'"
    callable := fun o => ((types.lookup o).map (·.2)).getD false
    call := fun c l x =>
      let x := { x with log := x.log.push (" ".intercalate (c :: l)) }
      let a := if c = self then answer else ganswer
      if a.startsWith "E" then (none, { x with exc := some a }) else (some a, x)
    setTrace := fun f o => set "setTrace" f o fun x => { x with trace := (f, o) }
    setProfile := fun f o => set "setProfile" f o fun x => { x with profile := (f, o) }
    setTraceAll := fun f o => set (all "setTrace") f o fun x => { x with trace := (f, o) }
    setProfileAll := fun f o => set (all "setProfile") f o fun x => { x with profile := (f, o) }
    traceObj := fun x => x.trace.2
    profileObj := fun x => x.profile.2
    fTrace := fun _ x => x.ftrace
    setFTrace := fun _ o x => { x with ftrace := o }
    parse := fun _ k f l x => match Parse.real tab (1 + n + kws.length) (k.map fun _ => 2 + n + kws.length) f l with
      | .ok (a, b) => let g (i : Nat) := (labels[i - 1]?).getD "?"; (some (a.map g, b.map g), x)
      | .error e => (none, { x with exc := some s!"{e.1}: {String.ofList e.2}" })
    typeError := fun t o x => { x with exc := some s!"TypeError: {String.ofList t}{String.ofList (((types.lookup o).map (·.1)).getD "?" |>.toList.take 50)}" }
    firstiter := fun x => x.first
    finalizer := fun x => x.last
    setFirstiter := fun o => set "setFirstiter" .null o fun x => { x with first := o }
    setFinalizer := fun o => set "setFinalizer" .null o fun x => { x with last := o }
    newHooks := fun x => (some "new", x)
    setItem := fun _ i o x => { x with log := x.log.push s!"{i} {o}" } }
  let x : X := { trace := (.trace, ← opt "trace"), profile := (.profile, ← opt "profile"), ftrace := ← opt "ftrace", first := ← opt "first", last := ← opt "last" }
  let x := if real then { x with trace := (.null, none), profile := (.null, none) } else x
  let fin (r : String) (x : X) : Json :=
    let fl (p : Func × Option String) : String := s!"{if p.1 = .null then 0 else 1} {nul p.2}"
    Json.mkObj [("ok", .arr (([r, x.exc.getD "-", nul x.ftrace, nul x.first, nul x.last] ++ (if real then [s!"{fl x.trace} {fl x.profile}"] else []) ++ x.log.toList).toArray.map .str))]
  let obj (r : Option String × X) : Json := fin (nul r.1) r.2
  let int (r : Int × X) : Json := fin (toString r.1) r.2
  let a := if let .str a := (j.getObjVal? "a").toOption.getD .null then a else "args"
  let w : Fin 8 := ⟨what % 8, Nat.mod_lt _ (by decide)⟩
  let arg ← opt "arg"
  match fn with
  | "call" => return obj (call_ W a "frame1" w arg x)
  | "profile" => return int (profile_ W a "frame1" w arg x)
  | "trace" => return int (trace_ W a "frame1" w arg x)
  | "settrace" => return obj (settrace_ W a x)
  | "settraceAll" => return obj (settraceAll_ W a x)
  | "gettrace" => return obj (gettrace_ W x)
  | "setprofile" => return obj (setprofile_ W a x)
  | "setprofileAll" => return obj (setprofileAll_ W a x)
  | "getprofile" => return obj (getprofile_ W x)
  | "setHooks" => return obj (setHooks_ W "args" (kw.map fun _ => "kw") x)
  | "getHooks" =>
    let r := getHooks_ W x
    -- The two items that were set, in their places
    let item (i : Nat) : String := ((r.2.log.toList.filterMap fun t => if t.startsWith s!"{i} " then some (String.ofList (t.toList.drop 2)) else none).getLast?).getD "NULL"
    return fin (s!"{nul r.1} {item 0} {item 1}") { r.2 with log := #[] }
  | _ => throw "?"
end PyLean.CoreLibs.Stf.Diff
