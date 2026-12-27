import PyLean.TextLibs.Et.IterLaw
import PyLean.TextLibs.Et.NameLaw
import PyLean.TextLibs.Et.BuildLaw

/-! Statements that are false for CPython 3.15.2 -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- The world of the law of itertext, but the tag of every element is an object that is no str and not None, such as a QName -/
def oddW : World (Q (List Z)) Z := { walkW 9 1 with
  attr := fun m o => match m, o with | "tag", .node _ => give (.the "QName") | m, o => (walkW 9 1).attr m o
  test := fun m a => match m, a with | "isinstance(_, str)", [.the _] => give false | m, a => (walkW 9 1).test m a }
/-- `itertext` yields the text of an element with a QName as its tag. -/
def ItertextQName : Prop := ∀ text : T, text ≠ [] → elemItertext oddW 9 (.node (.mk [] text [] [] [])) ([], []) = (.ok (), ([.str text], []))
theorem itertextQName_refuted : ¬ItertextQName := by
  intro h
  have h := h [65] (by simp)
  have h' : elemItertext oddW 9 (.node (.mk [] [65] [] [] [])) ([], []) = (.ok (), ([], [])) := rfl
  rw [h'] at h; simp at h

/-- The world of `_namespaces` in which the pieces of `t.rsplit("}", 1)` are counted, for a text without `}`: there is one, and two names for it are a ValueError -/
def braceW : World (Q Dict) Z := { nameW with
  pair := fun o => match o with | .tup [a, b] => give (a, b) | _ => raise (.exc "ValueError" [])
  call := fun m a => match m, a with
    | "_[1:]", [.str t] => give (.str (t.drop 1))
    | "_.rsplit(_, _)", [.str t, _, _] => give (.tup [.str t])
    | "_raise_serialization_error(_)", [_] => raise (.exc "TypeError" [])
    | m, a => nameW.call m a }
/-- For an element whose tag is a text without `}`, every exception of `_namespaces` is a TypeError, that of `_raise_serialization_error`. -/
def SerializeError : Prop := ∀ (tag : T) (e : Z) (s : Q Dict), 125 ∉ tag → namespacesOf braceW 2 (.node (.mk tag [] [] [] []), none) (noNames, []) = (.error e, s) → ∃ l, e = .exc "TypeError" l
theorem serializeError_refuted : ¬SerializeError := by
  intro h
  have h' : (namespacesOf braceW 2 (.node (.mk [123, 97] [] [] [] []), none) (noNames, [])).1 = .error (.exc "ValueError" []) := rfl
  obtain ⟨l, h⟩ := h [123, 97] (.exc "ValueError" []) (namespacesOf braceW 2 (.node (.mk [123, 97] [] [] [] []), none) (noNames, [])).2 (by decide) (by rw [← h'])
  simp at h

/-- What `end` of the C class returns, Modules/_elementtree.c:2851-2882: the element that is open last, whatever the tag; IndexError if none is open. Its effects on the builder are not stated. -/
def cEnd (s : Bld) (_ : T) : Option Nat := s.opened.head?
/-- What `close` of the C class returns, Modules/_elementtree.c:3064-3077: the first element, or None; elements that are still open are not looked at. -/
def cClose (s : Bld) : Option Nat := s.root
/-- `end` and `close` of the Python class return the same element as those of the C class, for any builder. -/
def BuilderTwins : Prop := ∀ (s : Bld) (tag : T), s.G → s.opened ≠ [] →
  (buildEnd buildW (.self, .str tag) (s, [])).1 = .ok (numZ (cEnd s tag)) ∧ (buildClose buildW .self (s, [])).1 = .ok (numZ (cClose s))
theorem builderTwins_refuted : ¬BuilderTwins := by
  intro h
  have h := (h { newBld with opened := [0], root := some 0, next := 1 } [] (.inl rfl) (by simp)).2
  rw [((refuseLaw_proven _ _ []).1 (by simp))] at h
  cases h
end PyLean.TextLibs.Et
