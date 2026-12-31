import PyLean.CoreLibs.Mdf.Model

/-! The world of the difftest difftest/corelibs_mdf.py. An object below 500 is its place in the table of the case, 600+k the C function k, 700+k the definition k, 800+k the function object number k that a call has made. -/

namespace PyLean.CoreLibs.Mdf.Real
open PyLean.CoreLibs.Flp (Exc T cs)

abbrev O := Nat
/-- sur: a str whose last character is a surrogate; mod: a module, with the exception of its `__repr__()` and of its `__setattr__()` -/
inductive Val | none | str (t : String) | sur (t : String) | obj | mod (repr set : Option Nat)
/-- A slot of the test: exec with its function, another one, one with an unknown number -/
structure Def where
  methods : Bool
  slots : Option (List (Slot O))
structure Out where
  log : List String := []
  made : Nat := 0
  /-- whether a warning is an error -/
  strict : Bool := false
abbrev R := St O Out
def raised (k : Nat) : Exc O := .out (1000 + k)
def note (t : String) (s : R) : R := { s with out := { s.out with log := s.out.log ++ [t] } }
def textOf : Val → T | .str t => cs t | .sur t => cs t ++ ['\ue000'] | _ => []
def isStr : Val → Bool | .str _ => true | .sur _ => true | _ => false
def excText : Exc O → String | .out e => s!"E{e - 1000}" | .msg c t => s!"{c}: {String.ofList t}" | .key k => s!"key v{k}"
def sO (o : O) : String := if o < 500 then s!"v{o}" else if o < 700 then s!"f{o - 600}" else if o < 800 then s!"d{o - 700}" else s!"F{o - 800}"

def world (tab : List Val) (fs : List (Int × Option Nat)) (defs : List Def) : World O Out :=
  let val (o : O) : Val := tab.getD o .none
  let isMod (o : O) : Bool := match val o with | .mod .. => true | _ => false
  let bad : Exc O := .msg "TypeError" (cs "bad argument type for built-in operation")
  let find (m : O) (key : String) (s : R) : Option O := ((s.mods m).dict.getD []).findSome? fun p => if isStr (val p.1) = true ∧ textOf (val p.1) = cs key then some p.2 else none
  { none := 0
    isModule := isMod
    isStr := fun o => isStr (val o)
    text := fun o => textOf (val o)
    typeName := fun o => cs (match val o with | .none => "NoneType" | .obj => "odd.Obj" | .mod .. => "odd.Mod" | _ => "str")
    methods := fun d => match defs[d - 700]? with | some r => if r.methods then some 0 else none | none => none
    slots := fun d => (defs[d - 700]?).bind (·.slots)
    repr := fun m s => match val m with
      | .mod (some k) _ => (.error (raised k), note s!"repr v{m}" s)
      | _ => (.ok (cs s!"<m{m}>"), note s!"repr v{m}" s)
    call := fun f m s => let (ret, e) := fs.getD (f - 600) (0, none); ((ret, e.map raised), note s!"call f{f - 600} v{m}" s)
    unraisable := fun e t s => note s!"unraisable {String.ofList t}: {excText e}" s
    nameObject := fun m s => if isMod m = false then (.error bad, s) else match find m "__name__" s with
      | some o => if isStr (val o) then (.ok o, s) else (.error (.msg "SystemError" (cs "nameless module")), s)
      | none => (.error (.msg "SystemError" (cs "nameless module")), s)
    filenameObject := fun m s => if isMod m = false then (.error bad, s) else match find m "__file__" s with
      | some o => (.ok (if isStr (val o) then o else 0), s)
      | none => (.ok 0, s)
    newFunction := fun d m name s => if [1, 3, 4, 8, 0x80, 0x82].contains (d.flags &&& 0x8f) then (.ok (800 + s.out.made), note s!"make {String.ofList d.name} v{m} v{name}" { s with out := { s.out with made := s.out.made + 1 } }) else (.error (.msg "SystemError" (d.name ++ cs "() method: bad call flags")), s)
    setAttr := fun m t f s =>
      let s := note s!"set v{m} {String.ofList t} {sO f}" s
      match val m with
      | .mod _ (some k) => (.error (raised k), s)
      | _ =>
        let d := (s.mods m).dict.getD []
        let same (p : O × O) : Bool := isStr (val p.1) && textOf (val p.1) == t
        (.ok (), s.on m fun r => { r with dict := some (if d.any same then d.map fun p => if same p then (p.1, f) else p else d ++ [((tab.findIdx? fun v => isStr v && textOf v == t).getD 0, f)]) })
    warn := fun t s => if s.out.strict then (.error (.msg "RuntimeWarning" t), s) else (.ok (), note ("warn " ++ String.ofList t) s)
    utf8 := fun o => match val o with
      | .str t => .ok (t.toUTF8.toList.map (·.toNat))
      | .sur t => .error (.msg "UnicodeEncodeError" (cs s!"'utf-8' codec can't encode character '\\udc80' in position {t.length}: surrogates not allowed"))
      | _ => .ok [] }
end PyLean.CoreLibs.Mdf.Real
