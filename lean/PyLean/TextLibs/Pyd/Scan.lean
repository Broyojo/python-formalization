import PyLean.TextLibs.Pyd.TopicsWrong

/-! Lib/pydoc.py: ModuleScanner.run and apropos (:2214-2296), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ModuleScanner.run (:2217-2280) -/
/-- `t.lower()`; a text that is too long for it is outside -/
def lowerM (t : T) : M T := match UnicodeObj.unicodeLower t with | .ok u => return u | _ => raise badShape
def Lower (t : T) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ u, UnicodeObj.unicodeLower t = .ok u → K u) ∧ ((∀ u, UnicodeObj.unicodeLower t ≠ .ok u) → y = (.error badShape, s))
theorem lower_iff {t s w} {y : R V} {K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Lower t s y K ↔ y = Then (lowerM t w s) k := by
  unfold Lower lowerM
  cases UnicodeObj.unicodeLower t with
  | ok u => exact ⟨fun q => (h u).1 (q.1 u rfl), fun q => ⟨fun _ e => (by cases e; exact (h _).2 q), fun n => absurd rfl (n u)⟩⟩
  | error e => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def noFind (v : V) : X := typeX (cs "find() argument 1 must be str, not " ++ (if v = .none then cs "None" else typeName v))
/-- `if name.lower().find(key) >= 0: callback(path, modname, desc)`, for the line modname - desc -/
def offer (callback key path : V) (modname : T) (desc : V) : M V := do
  let d ← textOr desc concatX
  let line ← lowerM (modname ++ (cs " - " ++ d))
  let k ← textOr key noFind
  if k <:+: line then call "call" [callback, path, .str modname, desc] else return .none
def OfferAt (callback key path : V) (modname : T) (desc : V) (w : World) (s : S) (y : R V) : Prop := TextOr desc concatX s y fun d => Lower (modname ++ (cs " - " ++ d)) s y fun line => TextOr key noFind s y fun k =>
  (k <:+: line → y = w.ask "call" [callback, path, .str modname, desc] s) ∧ (¬k <:+: line → y = (.ok .none, s))
theorem offer_iff {c k p m d w s y} : OfferAt c k p m d w s y ↔ y = offer c k p m d w s := by
  unfold offer; simp only [bind_run, ite_run]; exact textOr_iff fun _ => lower_iff fun _ => textOr_iff fun _ => if_iff Iff.rfl Iff.rfl
def builtinStep (callback key x : V) : M V := do
  let m ← text x
  if m = cs "__main__" then return .none else
  if key = .none then call "call" [callback, .none, x, st ""] else
  let d ← readP (← call "__import__" [x]) "__doc__"
  let d ← asText (if d.truth = true then d else st "") "split"
  offer callback key .none m (.str ((splitC 10 d).headD []))
/-- A module of the interpreter, but not __main__: its name for each key None, and else the first line of its docstring -/
def BuiltinStep (callback key x : V) (w : World) (s : S) (y : R V) : Prop := IsText x s y fun m => (m = cs "__main__" → y = (.ok .none, s)) ∧ (¬m = cs "__main__" →
  (key = .none → y = w.ask "call" [callback, .none, x, .str []] s) ∧ (¬key = .none → On (w.ask "__import__" [x] s) y fun q s => ReadP q "__doc__" w s y fun d s =>
    ∀ e, (d.truth = true → e = d) → (¬d.truth = true → e = .str []) → AsText e "split" s y fun d => ∀ l r, Parts 10 d (l :: r) → OfferAt callback key .none m (.str l) w s y))
theorem head_parts {c t} {P : T → Prop} : (∀ l r, Parts c t (l :: r) → P l) ↔ P ((splitC c t).headD []) := by
  constructor
  · intro h
    cases e : splitC c t with
    | nil => exact absurd e (splitC_ne _ _)
    | cons l r => exact h l r (parts_iff.2 e.symm)
  · intro h l r p; rw [← parts_iff.1 p] at h; exact h
theorem builtinStep_iff {c k x w s y} : BuiltinStep c k x w s y ↔ y = builtinStep c k x w s := by
  unfold builtinStep BuiltinStep; simp only [bind_run, ite_run, ask_run, or_other, head_parts]
  exact isText_iff fun _ => if_iff Iff.rfl (if_iff Iff.rfl (on_iff fun _ _ => readP_iff fun _ _ => asText_iff fun _ => offer_iff))
/-- `if onerror: onerror(modname)` -/
def failing (onerror m : V) : M V := if onerror.truth = true then call "call" [onerror, m] else return .none
/-- What is known of a module: None behind an error that is passed over, or else a pair of description and path -/
def sourceInfo (loader m onerror : V) : M (Option (V × V)) := fun w s =>
  Else ((do call "call" [← readP loader "get_source", m] : M V) w s) ["Exception"] (fun _ s => Then (failing onerror m w s) fun _ s => (.ok none, s)) fun source s => (do
    let d ← call "source_synopsis" [← call "io.StringIO" [source]]
    let desc := if d.truth = true then d else st ""
    if (← call "hasattr" [loader, st "get_filename"]).truth = true then return some (desc, ← call "call" [← readP loader "get_filename", m]) else return some (desc, .none) : M (Option (V × V))) w s
def loadInfo (spec m onerror : V) : M (Option (V × V)) := fun w s =>
  Else (w.ask "importlib._bootstrap._load" [spec] s) ["ImportError"] (fun _ s => Then (failing onerror m w s) fun _ s => (.ok none, s)) fun module s => (do
    let desc ← (if (← readP module "__doc__").truth = true then do return .str (← line0 (← asText (← readP module "__doc__") "splitlines")) else return st "" : M V)
    return some (desc, ← call "getattr" [module, st "__file__", .none]) : M (Option (V × V))) w s
end PyLean.TextLibs.Pdb.Out.Dt.Pd
