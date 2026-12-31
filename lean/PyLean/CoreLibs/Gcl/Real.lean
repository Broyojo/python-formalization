import PyLean.CoreLibs.Gcl.Laws

/-! The world of the difftest difftest/corelibs_gcl.py. An object is a word: the generator k is `gk`, its frame `fk`, its frame object `nk`, the room in that `dk`, its code `codek`. -/

namespace PyLean.CoreLibs.Gcl.Real
open PyLean.CoreLibs.Flp (Exc T cs)

abbrev O := String
structure Recipe where
  kind : Nat
  coroutine : Bool
  first : Nat
  /-- the opcode and the oparg at the instruction -/
  unit : Nat × Nat
  /-- what stands around the place where the body waits: `none` nothing, else what the handler does -/
  react : Option String
  arg0 : O
  closes : Bool
  bad : Option Nat
structure Out where
  log : List String := []
  /-- the generators whose frame object someone holds -/
  held : List Nat := []
  tool : Bool := false
abbrev R := St O Out
abbrev X := Exc O

def note (t : String) (s : R) : R := { s with out := { s.out with log := s.out.log ++ [t] } }
def raised (k : Nat) : X := .out s!"E{k}"
/-- The digits of a word as a number -/
def num (o : O) : Nat := (o.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0
def world (rs : List Recipe) : World O Out :=
  let rec_ (o : O) : Recipe := (rs[num o]?).getD ⟨0, false, 2, (0, 0), none, "", false, none⟩
  { none := "None"
    frameOf := fun g => s!"f{num g}"
    data := fun n => s!"d{num n}"
    first := fun c => (rec_ c).first
    coroutine := fun c => (rec_ c).coroutine
    kind := fun g => (rec_ g).kind
    shared := fun w n => w.held.contains (num n)
    unit := fun _ c _ => (rec_ c).unit
    noTools := fun w _ => !w.tool
    makeObject := fun f s => let n := s!"n{num f}"; (.ok n, (s.onFrame f fun r => { r with obj := some n }).onObj n fun _ => ⟨f, none, false⟩)
    warn := fun _ s => note "warn coroutine 'body' was never awaited" s
    closeIter := fun it s => match it with
      | none => (.ok (), s)
      | some it => if (rec_ it).closes then (match (rec_ it).bad with | none => .ok () | some k => .error (raised k), note s!"close {it}" s) else (.ok (), s)
    send := fun g e s =>
      let r := rec_ g
      let unwind (s : R) : R := if s.out.tool then note "unwind" s else s
      match r.react with
      | none => (.err e, unwind s)
      | some t =>
        let s := note "thrown" s
        match t with
        | "raise" => (.err e, unwind s)
        | "ret" => (.ret (if r.kind = 2 then "None" else "r"), s)
        | "retv" => (.ret r.arg0, s)
        | "yield" => (.next "y", s)
        | "pass" => if r.kind = 1 then (.ret "None", s) else (.next "None", s)
        | t => (.err (some (raised (num t))), unwind s)
    isExit := fun e => match e with | .msg c _ => c == "GeneratorExit" | .out o => o == "E2" | _ => false }
/-- The memory of a frame object is not the frame of a generator. -/
theorem apart (rs : List Recipe) (o g : O) : (world rs).data o ≠ (world rs).frameOf g := by
  show s!"d{num o}" ≠ s!"f{num g}"
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [toString] at this
end PyLean.CoreLibs.Gcl.Real
