import PyLean.TextLibs.PlistXmlReadProps

/-!
The empty `<key></key>` in the XML reader (`textlibs-plist-xml-empty-key`). `end_dict` (:259) and
`end_key` (:265) test `if self.current_key:`, so an empty key counts as no key, while
`add_object` (:231) tests `is not None`, so it is a key there. A dict closed right after
`<key></key>` is accepted and leaves `current_key = ''` behind, and the next value read anywhere
is stored under `''` in whatever dict is on top of the stack then.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs

/-- expat's events for `<plist><dict><key>K</key></dict></plist>` (no character data event for
an empty key). -/
def danglingKeyEvs (k : List Nat) : List XEv :=
  [.start [112, 108, 105, 115, 116] 1, .start [100, 105, 99, 116] 1, .start [107, 101, 121] 1] ++
  (if k = [] then [] else [.chars k 1]) ++
  [.stop [107, 101, 121] 1, .stop [100, 105, 99, 116] 1, .stop [112, 108, 105, 115, 116] 1]

/-- A dict whose last key has no value is refused, whatever the key's text (as `end_dict` does
for a non-empty key, :259-261: `ValueError("missing value for key 'K' at line N")`). -/
def XmlMissingValueRefused : Prop :=
  ∀ (cv : XConv) (k : List Nat) (s : XS), xInit 1 (.ok .dict) false = .ok s →
    ∃ e, parseX cv 400 (danglingKeyEvs k) none s = .error e

/-- `int()` and `float()` are not called on these streams; any behaviour of them will do. -/
def cv0 : XConv := ⟨fun _ _ => .ok 0, fun _ => .ok 0⟩

/-- `_PlistParser(dict, False)` as `__init__` leaves it. -/
def xs0 : XS := ⟨[], [], none, none, none, .ok .dict, false⟩

/-- With the empty key the parse returns the empty dict (measured on 3.15.2: `{}`), where any
other key raises. -/
theorem xmlEmptyKey_accepted :
    xInit 1 (.ok .dict) false = .ok xs0 ∧
    parseX cv0 400 (danglingKeyEvs []) none xs0 = .ok (some (.ref 0), [.dict []]) := by
  exact ⟨rfl, by decide +kernel⟩

theorem xmlMissingValueRefused_refuted : ¬ XmlMissingValueRefused := by
  intro h
  obtain ⟨e, he⟩ := h cv0 [] xs0 xmlEmptyKey_accepted.1
  rw [xmlEmptyKey_accepted.2] at he
  cases he

end PyLean.TextLibs.Plist
