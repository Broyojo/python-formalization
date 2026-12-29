import PyLean.TextLibs.Fi.Small

/-! Lib/fileinput.py:401-423: hook_compressed and hook_encoded, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (atM AtM at_iff)

/-- `"b" in mode`; in a bytes object no text can be. -/
def bIn (m : V) : M Bool := if (bytesIn m).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else inM (st "b") m
def BIn {β : Type} (m : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((∃ t, m = bytesV t) → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(∃ t, m = bytesV t) → InAt (.str (cs "b")) m w s y K)
theorem bIn_iff {β : Type} {m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : BIn m w s y K ↔ y = Then (bIn m w s) k := by
  have e : (∃ t, m = bytesV t) ↔ (bytesIn m).isSome = true := by rw [Option.isSome_iff_exists]; exact exists_congr fun _ => bytesIn_some.symm
  unfold BIn bIn; rw [ite_run, then_ite, e]; exact if_iff Iff.rfl (in_iff h)
/-- filename, mode, encoding, errors -/
abbrev HookArgs := V × V × Option V × Option V
def wrapM (m e r t : V) : M V := do if (← bIn m) = true then return t else call "io.TextIOWrapper" [t] (kws [("encoding", e), ("errors", r)])
def WrapAt (m e r t : V) (w : World) (s : S) (y : R V) : Prop := BIn m w s y fun b s => (b = true → y = (.ok t, s)) ∧ (¬b = true → y = w.ask "io.TextIOWrapper" [t] s [(cs "encoding", e), (cs "errors", r)])
theorem wrap_iff {m e r t w s y} : WrapAt m e r t w s y ↔ y = wrapM m e r t w s := by unfold WrapAt wrapM; rw [bind_run]; exact bIn_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def byExt (f m e r : V) : M V := do
  let x ← atM (← call "os.path.splitext" [f]) 1
  if (← truthM (← eqM x (st ".gz"))) = true then do let t ← meth (← call "import" [st "gzip"]) "open" [f, m]; wrapM m e r t
  else if (← truthM (← eqM x (st ".bz2"))) = true then do let t ← meth (← call "import" [st "bz2"]) "BZ2File" [f, m]; wrapM m e r t
  else call "open" [f, m] (kws [("encoding", e), ("errors", r)])
def ByExt (f m e r : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.splitext" [f] s) y fun p s => AtM p 1 w s y fun x s =>
  Compared x (.str (cs ".gz")) w s y fun v s => Truth v w s y fun b s =>
    (b = true → On (w.ask "import" [.str (cs "gzip")] s) y fun g s => Meth g "open" [f, m] w s y fun t s => WrapAt m e r t w s y) ∧
    (¬b = true → Compared x (.str (cs ".bz2")) w s y fun v s => Truth v w s y fun b s =>
      (b = true → On (w.ask "import" [.str (cs "bz2")] s) y fun g s => Meth g "BZ2File" [f, m] w s y fun t s => WrapAt m e r t w s y) ∧
      (¬b = true → y = w.ask "open" [f, m] s [(cs "encoding", e), (cs "errors", r)]))
theorem byExt_iff {f m e r w s y} : ByExt f m e r w s y ↔ y = byExt f m e r w s := by
  unfold ByExt byExt; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => at_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => meth_iff fun _ _ => wrap_iff)
    (compared_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => meth_iff fun _ _ => wrap_iff) Iff.rfl)
def compressed (a : HookArgs) : M V :=
  if dflt a.2.2.1 .none = .none then do if (← bIn a.2.1) = true then byExt a.1 a.2.1 .none (dflt a.2.2.2 .none) else byExt a.1 a.2.1 (st "locale") (dflt a.2.2.2 .none)
  else byExt a.1 a.2.1 (dflt a.2.2.1 .none) (dflt a.2.2.2 .none)
def CompressedAt (a : HookArgs) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2.1 .none e → ∀ r, Arg a.2.2.2 .none r →
  (e = .none → BIn a.2.1 w s y fun b s => (b = true → ByExt a.1 a.2.1 .none r w s y) ∧ (¬b = true → ByExt a.1 a.2.1 (.str (cs "locale")) r w s y)) ∧ (¬e = .none → ByExt a.1 a.2.1 e r w s y)
theorem compressed_iff {a w s y} : CompressedAt a w s y ↔ y = compressed a w s := by
  unfold CompressedAt compressed; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, ite_run, bind_run]
  exact if_iff (bIn_iff fun _ _ => by rw [ite_run]; exact if_iff byExt_iff byExt_iff) byExt_iff

/-- The function openhook that hook_encoded gives, with the two values that it keeps -/
def openhook (e r : V) : V := V.list [.str (cs "openhook"), e, r]
def encoded (a : V × Option V) : M V := return openhook a.1 (dflt a.2 .none)
def EncodedAt (a : V × Option V) (_ : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.2 .none r → y = (.ok (openhook a.1 r), s)
theorem encoded_iff {a w s y} : EncodedAt a w s y ↔ y = encoded a w s := by unfold EncodedAt; rw [one_iff fun _ => arg_iff]; rfl
/-- `hook_encoded(encoding, errors)(filename, mode)` -/
def hooked (a : (V × Option V) × V × V) : M V := call "open" [a.2.1, a.2.2] (kws [("encoding", a.1.1), ("errors", dflt a.1.2 .none)])
def HookedAt (a : (V × Option V) × V × V) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.1.2 .none r → y = w.ask "open" [a.2.1, a.2.2] s [(cs "encoding", a.1.1), (cs "errors", r)]
theorem hooked_iff {a w s y} : HookedAt a w s y ↔ y = hooked a w s := by unfold HookedAt; rw [one_iff fun _ => arg_iff]; rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
