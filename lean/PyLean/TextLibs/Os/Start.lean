import PyLean.TextLibs.Os.Paths
import PyLean.TextLibs.Os.PathsWrong

/-! Lib/os.py: the helpers that run while the module is made, _exists, _get_exports_list and _add (:41-48, 117-119), with the laws, and wrong functions that these refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `name in globals()` -/
def existsP (name : V) : M V := do let g ← call "globals"; call "in" [name, g]
/-- `[n for n in l if n[0] != '_']` -/
def publicOf : List T → List T → M V
  | [], acc => return V.list (acc.map .str)
  | [] :: _, _ => raise (indexX "string")
  | (c :: t) :: l, acc => publicOf l (if c = 95 then acc else acc ++ [c :: t])
def exportsList (module : V) : M V := fun w s => Else ((do let a ← call "getattr" [module, st "__all__"]; call "list" [a] : M V) w s) ["AttributeError"] (fun _ s => (do let l ← textsM (← call "dir" [module]); publicOf l []) w s) fun v s => (.ok v, s)
def addP (str fn : V) : M V := do
  if (← call "in" [fn, ← nameM "_globals"]).truth = true then do
    if (← call "in" [str, ← nameM "_have_functions"]).truth = true then do
      let q ← nameM "_set"
      let v ← call "getitem" [← nameM "_globals", fn]
      let _ ← call "add" [q, v]
      return .none
    else return .none
  else return .none

def ExistsLaw (p : V → M V) : Prop := ∀ n w s, On (w.ask "globals" [] s) (p n w s) fun g s1 => p n w s = w.ask "in" [n, g] s1
/-- The names of l that do not begin with an underscore, in their order; an empty name is an IndexError. -/
def PublicOf (l : List T) (s : S) (y : R V) : Prop := ([] ∈ l → y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)) ∧ ([] ∉ l → y = (.ok (V.list ((l.filter fun t => t.head? ≠ some 95).map .str)), s))
/-- A list of `__all__`; when there is an AttributeError, also one while this list is made, the public names of dir -/
def ExportsAt (module : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x => On (w.ask "getattr" [module, .str (cs "__all__")] s) x fun a s => x = w.ask "list" [a] s) ["AttributeError"] y (fun _ s => On (w.ask "dir" [module] s) y fun l s => IsTexts l s y fun l => PublicOf l s y) fun v s => y = (.ok v, s)
/-- The function called fn goes into _set when the module has it and str is one of _have_functions, which is asked second and only then. -/
def AddAt (str fn : V) (w : World) (s : S) (y : R V) : Prop := OfName s "_globals" y fun g => On (w.ask "in" [fn, g] s) y fun b s => (¬b.truth = true → y = (.ok .none, s)) ∧ (b.truth = true → OfName s "_have_functions" y fun h => On (w.ask "in" [str, h] s) y fun b s => (¬b.truth = true → y = (.ok .none, s)) ∧
  (b.truth = true → OfName s "_set" y fun q => OfName s "_globals" y fun g => On (w.ask "getitem" [g, fn] s) y fun v s => On (w.ask "add" [q, v] s) y fun _ s => y = (.ok .none, s)))
theorem publicOf_eq (w : World) (s : S) : ∀ l acc, publicOf l acc w s = if [] ∈ l then (.error (indexX "string"), s) else (.ok (V.list ((acc ++ l.filter fun t => t.head? ≠ some 95).map .str)), s)
  | [], acc => by simp [publicOf, pure_run]
  | [] :: l, acc => by simp [publicOf, raise_run]
  | (c :: t) :: l, acc => by
    unfold publicOf; rw [publicOf_eq w s l]
    by_cases h : c = 95 <;> simp [h]
theorem publicOf_iff {l w s y} : PublicOf l s y ↔ y = publicOf l [] w s := by
  rw [publicOf_eq]; exact if_iff Iff.rfl (by rw [List.nil_append])
theorem exports_iff {m w s y} : ExportsAt m w s y ↔ y = exportsList m w s := by
  unfold exportsList; simp only [bind_run, ask_run]
  exact tried_iff (fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => on_iff fun _ _ => isTexts_iff fun _ => publicOf_iff) fun _ _ => Iff.rfl
theorem not_first {β : Type} {c : Prop} [Decidable c] {y a b : R β} {A B : Prop} (h1 : A ↔ y = a) (h2 : B ↔ y = b) : ((¬c → B) ∧ (c → A)) ↔ y = if c then a else b := by rw [And.comm]; exact if_iff h1 h2
theorem add_iff {a f w s y} : AddAt a f w s y ↔ y = addP a f w s := by
  unfold addP; simp only [bind_run, ask_run, ite_run]
  exact ofName_iff fun _ => on_iff fun _ _ => not_first (ofName_iff fun _ => on_iff fun _ _ => not_first (ofName_iff fun _ => ofName_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
def ExportsLaw (p : V → M V) : Prop := ∀ m w s, ExportsAt m w s (p m w s)
def AddLaw (p : V → V → M V) : Prop := ∀ a f w s, AddAt a f w s (p a f w s)
def StartHere : Prop := ExistsLaw existsP ∧ ExportsLaw exportsList ∧ AddLaw addP
theorem startHere : StartHere := ⟨fun _ _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl, fun _ _ _ => exports_iff.2 rfl, fun _ _ _ _ => add_iff.2 rfl⟩

theorem existsP_wrong {p} (w) (d : look [] (p (st "fork") w pS) ≠ look [] (existsP (st "fork") w pS)) : ¬ExistsLaw p := fun L => off [] (show _ = existsP (st "fork") w pS from (on_iff (k := fun g s => w.ask "in" [st "fork", g] s) fun _ _ => Iff.rfl).1 (L _ w pS)) d
/-- The names of a function are asked. -/
theorem existsP_wrong1 : ¬ExistsLaw (fun n => do let g ← call "locals"; call "in" [n, g]) := existsP_wrong (tell [o 1, yes]) (by decide +kernel)
/-- The value is the result. -/
theorem existsP_wrong2 : ¬ExistsLaw (fun n => do let g ← call "globals"; call "get" [g, n]) := existsP_wrong (tell [o 1, yes]) (by decide +kernel)
/-- It says when a name is not there. -/
theorem existsP_wrong3 : ¬ExistsLaw (fun n => do let b ← existsP n; return .bool (!b.truth)) := existsP_wrong (tell [o 1, yes]) (by decide +kernel)
theorem exportsList_wrong {p} (w) (d : look [] (p (.obj 5) w pS) ≠ look [] (exportsList (.obj 5) w pS)) : ¬ExportsLaw p := fun L => off [] (exports_iff.1 (L _ w pS)) d
/-- The names with an underscore are there too. -/
theorem exportsList_wrong1 : ¬ExportsLaw (fun m => tryX (do let a ← call "getattr" [m, st "__all__"]; call "list" [a]) ["AttributeError"] fun _ => call "dir" [m]) := exportsList_wrong (tell [AE, vl [st "_exit", st "fork"]]) (by decide +kernel)
/-- `__all__` itself is given, so that a change of it is seen. -/
theorem exportsList_wrong2 : ¬ExportsLaw (fun m => tryX (call "getattr" [m, st "__all__"]) ["AttributeError"] fun _ => exportsList m) := exportsList_wrong (tell [o 1, o 2]) (by decide +kernel)
/-- Without `__all__` it is an error. -/
theorem exportsList_wrong3 : ¬ExportsLaw (fun m => do let a ← call "getattr" [m, st "__all__"]; call "list" [a]) := exportsList_wrong (tell [AE, vl [st "fork"]]) (by decide +kernel)
/-- The names with an underscore are the ones that come. -/
theorem exportsList_wrong4 : ¬ExportsLaw (fun m => tryX (do let a ← call "getattr" [m, st "__all__"]; call "list" [a]) ["AttributeError"] fun _ => do let l ← textsM (← call "dir" [m]); return V.list ((l.filter fun t => t.head? = some 95).map .str)) := exportsList_wrong (tell [AE, vl [st "_exit", st "fork"]]) (by decide +kernel)
def aS : S := have_ [("os._globals", .obj 1), ("os._have_functions", .obj 2), ("os._set", .obj 3)]
theorem addP_wrong {p} (w) (d : look [] (p (st "HAVE_A") (st "a") w aS) ≠ look [] (addP (st "HAVE_A") (st "a") w aS)) : ¬AddLaw p := fun L => off [] (add_iff.1 (L _ _ w aS)) d
/-- The name is put in and not the function. -/
theorem addP_wrong1 : ¬AddLaw (fun a f => altered (renamed "add" fun c => { c with args := c.args.take 1 ++ [f] }) (addP a f)) := addP_wrong (tell [yes, yes, o 7]) (by decide +kernel)
/-- Whether the system has it is not asked. -/
theorem addP_wrong2 : ¬AddLaw (fun a f w => addP a f { w with run := fun c s => if c.args = [a, .obj 2] then (.ok (.bool true), s.attrs) else w.run c s }) := addP_wrong (tell [yes, no]) (by decide +kernel)
/-- The two names are the wrong way round. -/
theorem addP_wrong3 : ¬AddLaw (fun a f => addP f a) := addP_wrong (tell [no]) (by decide +kernel)
/-- A function that the module has not is a KeyError. -/
theorem addP_wrong4 : ¬AddLaw (fun _ f => do let q ← nameM "_set"; let v ← call "getitem" [← nameM "_globals", f]; let _ ← call "add" [q, v]; return .none) := addP_wrong (tell [no]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
