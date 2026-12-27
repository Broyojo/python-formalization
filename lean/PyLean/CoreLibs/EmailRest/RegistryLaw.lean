import PyLean.CoreLibs.EmailRest.HeaderRegWrongDefs
import PyLean.CoreLibs.EmailRest.LawLoops

/-! `HeaderRegistry`: which class a header gets; and the repr of a Group, which is not closed. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)

/-- The attributes of the factory; the registry has the newest entry first. -/
structure Factory where
  reg : List (T × Val) := []
  base : Val := .none
  default : Val := .none
/-- `d.get(k, x)` -/
def findOr (k : T) (x : Val) : List (T × Val) → Val
  | [] => x
  | p :: r => if p.1 = k then p.2 else findOr k x r
def nameOf : Val → T | .obj n => cs n | _ => []
/-- `lower` is any function, `D` the default map. -/
def factoryOut (lower : T → T) (D : List (T × Val)) : Out' Factory where
  attr n o s := match n with
    | "registry" => .obj "registry" | "base_class" => s.base | "default_class" => s.default | "__name__" => .str (nameOf o) | _ => .none
  setattr n _ v s := match n with
    | "registry" => (match v with | .clo "dict" [] => { s with reg := [] } | _ => s) | "base_class" => { s with base := v } | "default_class" => { s with default := v } | _ => s
  call n a s := match n, a with
    | "{}", _ => (.ok (.clo "dict" []), s)
    | "_.lower()", [.str t] => (.ok (.str (lower t)), s)
    | "_[_] = _", [_, .str k, v] => (.ok .none, { s with reg := (k, v) :: s.reg })
    | "_.update(_)", _ => (.ok .none, { s with reg := D ++ s.reg })
    | "_.get(_, _)", [_, .str k, d] => (.ok (findOr k d s.reg), s)
    | "_ + _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | "type(_, _, _)", a => (.ok (.clo "type" a), s)
    | _, _ => (.error (.exc "TypeError" []), s)
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
/-- The new class of `c` and the base class -/
def classWith (c base : Val) : Val := .clo "type" [.str (cs "_" ++ nameOf c), .tup [c, base], .clo "dict" []]
structure Factories where
  make : ∀ {U O : Type}, World U O → O × Option O × Option O × Option O → M U O Unit := @registryInit
  map : ∀ {U O : Type}, World U O → O × O × O → M U O Unit := @mapToType
  get : ∀ {U O : Type}, World U O → O × O → M U O O := @getClass
def mapAll (F : Factories) (W : World (Store Factory) Val) : List (T × Val) → LM Factory Unit
  | [] => return ()
  | (n, c) :: r => do F.map W (.obj "self", .str n, c); mapAll F W r
/-- A factory is made, any names are mapped to classes in turn, and the class for a name is asked for. It is made of the class that was mapped last to a name that is the same in lower case; without one, of that in the default map, if this is used; and else of the default class. -/
def FactoryLawOf (F : Factories) : Prop := ∀ (lower : T → T) (D : List (T × Val)) (base default : Val) (use : Bool) (maps : List (T × Val)) (name : T) (s : Factory),
  let W := (factoryOut lower D).W
  ((do F.make W (.obj "self", some base, some default, some (.bool use)); mapAll F W maps; F.get W (.obj "self", .str name) : LM Factory Val) ⟨s, []⟩).1 =
    .ok (classWith (findOr (lower name) default ((maps.map fun p => (lower p.1, p.2)).reverse ++ if use = true then D else [])) base)
def FactoryLaw : Prop := FactoryLawOf {}

variable (lower : T → T) (D : List (T × Val))
theorem mapAll_run : ∀ (maps : List (T × Val)) (s : Factory), mapAll {} (factoryOut lower D).W maps ⟨s, []⟩ = (.ok (), ⟨{ s with reg := (maps.map fun p => (lower p.1, p.2)).reverse ++ s.reg }, []⟩)
  | [], s => rfl
  | (n, c) :: r, s => by
    unfold mapAll
    rw [bind_run, show ({} : Factories).map (factoryOut lower D).W (.obj "self", .str n, c) ⟨s, []⟩ = (.ok (), ⟨{ s with reg := (lower n, c) :: s.reg }, []⟩) from rfl]; dsimp only
    rw [mapAll_run r]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem factoryLaw_proven : FactoryLaw := by
  intro lower D base default use maps name s W
  have h : registryInit W (.obj "self", some base, some default, some (.bool use)) ⟨s, []⟩ = (.ok (), ⟨⟨if use = true then D else [], base, default⟩, []⟩) := by
    cases use
    · rfl
    · show _ = (Except.ok (), Store.mk (Factory.mk D base default) []); conv => rhs; rw [← List.append_nil D]
      rfl
  dsimp only
  rw [bind_run, h]; dsimp only; rw [bind_run, mapAll_run]; rfl
/-- The law is false for a factory that looks for the name as it is written, and for one that stores it so. -/
theorem gcCase_law_wrong : ¬FactoryLawOf { get := @gcCase } := by
  intro h
  have := h (fun t => t.map fun c => if c = 65 then 97 else c) [([97], .obj "C")] (.obj "B") (.obj "D") true [] [65] {}
  revert this
  show ¬(Except.ok (classWith (.obj "D") (.obj "B")) = Except.ok (classWith (.obj "C") (.obj "B")))
  intro e; simp [classWith, nameOf] at e
theorem mtCase_law_wrong : ¬FactoryLawOf { map := @mtCase } := by
  intro h
  have := h (fun t => t.map fun c => if c = 65 then 97 else c) [] (.obj "B") (.obj "D") true [([65], .obj "C")] [65] {}
  revert this
  show ¬(Except.ok (classWith (.obj "D") (.obj "B")) = Except.ok (classWith (.obj "C") (.obj "B")))
  intro e; simp [classWith, nameOf] at e

/-! ### repr of a Group -/

/-- `t.format(...)`: each pair of braces is the next text -/
def fill : T → List T → T
  | 123 :: 125 :: r, a :: l => a ++ fill r l
  | 123 :: 33 :: 114 :: 125 :: r, a :: l => a ++ fill r l
  | c :: r, l => c :: fill r l
  | [], _ => []
/-- The values of the attributes are the texts that `format` writes for them. -/
def groupOut (name disp addrs : T) : Out' Unit where
  attr n _ _ := match n with | "__name__" => .str name | "display_name" => .str disp | "addresses" => .str addrs | _ => .none
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.format(_, _, _)", [.str t, .str a, .str b, .str c] => (.ok (.str (fill t [a, b, c])), s)
    | _, _ => (.error (.exc "TypeError" []), s)
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
/-- as many `(` as `)` -/
abbrev Balanced (t : T) : Prop := t.count 40 = t.count 41
/-- If the name of the class and the reprs of the display name and of the addresses have as many opening as closing parentheses, then the repr of the group too. -/
def GroupReprClosesOf (f : ∀ {U O : Type}, World U O → O → M U O O) : Prop := ∀ (name disp addrs r : T), Balanced name → Balanced disp → Balanced addrs → (f (groupOut name disp addrs).W (.obj "self") ⟨(), []⟩).1 = .ok (.str r) → Balanced r
def GroupReprCloses : Prop := GroupReprClosesOf @groupRepr
theorem groupRepr_refuted : ¬GroupReprCloses := by
  intro h
  exact absurd (h (cs "Group") (cs "'a'") (cs "()") (cs "Group(display_name='a', addresses=()") (by decide) (by decide) (by decide) (by rfl)) (by decide)
end PyLean.CoreLibs.EmailRest
