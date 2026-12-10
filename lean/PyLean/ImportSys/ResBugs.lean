import PyLean.ImportSys.ResDiff

/-!
Refuted `importlib.resources` statements (CPython 3.15.2). The counterexamples run the knot
dispatcher with the difftest's scripted objects (`ImportSys/ResDiff.lean`, no objects).
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

/-- The functional API documents `read_binary(my_module, "pics/painting.png")` and
`read_binary(my_module, "pics", "painting.png")` as equivalent
(`Doc/library/importlib.resources.rst:127-130`); both go through
`files(anchor).joinpath(*path_names)` (`_functional.py:81-84`). (The `Traversable.joinpath` docs,
`importlib.resources.abc.rst:135-140`, warn that some implementations take a single argument;
the stdlib's own adapter is one, and the functional API passes several anyway.)
Statement: for a package whose loader has only a legacy (pre-`files()`) reader, so that
`files()` is a `CompatibilityFiles.SpecPath`, `joinpath` with two names does not fail. -/
def CompatJoinpathMulti : Prop :=
  ∀ (S O : Type) (X : OExt S O) (T : Ext S O) (n : Nat) (sp r a b : V O) (s : S),
    ∃ s' v, callm (knot X T (n + 1)) (.specPath sp r) "joinpath" [a, b] [] s = (s', .ok v)

/-- Refuted: `SpecPath.joinpath(self, other)` (`_adapters.py:69`) takes one name, so two raise
`TypeError` before the body runs (the knot's arity check, difftested by `rf`). -/
theorem compatJoinpathMulti_refuted : ¬ CompatJoinpathMulti := by
  intro h
  obtain ⟨s', v, hv⟩ := h RS Nat (scriptX #[]) (scriptT #[] .null 0) 0 .none .none
    (.str (u "pics")) (.str (u "painting.txt")) {}
  simp [callm, knot, knotGetattr, travMethods, knotCall] at hv

/-- `TraversableReader.files()` (`simple.py:105-106`) returns the reader's `ResourceContainer`,
the documented purpose of `simple.py` ("an implementation of TraversableResources from a
simple reader"). -/
def TraversableReaderFiles : Prop :=
  ∀ (S O : Type) (s : S), ∃ s' v, (travReaderFiles (S := S) (O := O)) s = (s', .ok v)

/-- Refuted: `ResourceContainer` leaves `Traversable.name` abstract, so instantiating it always
raises `TypeError` (gh-145260). -/
theorem traversableReaderFiles_refuted : ¬ TraversableReaderFiles := by
  intro h
  obtain ⟨s', v, hv⟩ := h Unit Unit ()
  simp [travReaderFiles, RE.raise] at hv

end PyLean.ImportSys.Rsrc
