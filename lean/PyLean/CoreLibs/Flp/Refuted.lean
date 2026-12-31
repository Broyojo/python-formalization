import PyLean.CoreLibs.Flp.Wrong

/-! What one would expect of the proxy of f_locals and what CPython 3.15.2 does not do -/

namespace PyLean.CoreLibs.Flp

/-- The exception that ends the merge of `p |= d` and of `p.update(d)` is the one that comes out. -/
def MergeTells : Prop := ∀ {O S : Type} [DecidableEq O] (W : World O S) (p f o : O) (s : St O S) (e : Exc O) (s' : St O S), merge_ W f o s = (.error (some e), s') → inplaceOr_ W p f o s = (.error e, s') ∧ update_ W f o s = (.error e, s')
/-- `x | p` for an x that is neither a dict nor a proxy is NotImplemented, as dict_or() does it for `x | d`; the interpreter makes a TypeError of it. -/
def OrRefuses : Prop := ∀ {O S : Type} [DecidableEq O] (W : World O S) (x p : O) (s : St O S), Foreign W x → or_ W x p s = (.ok .notImplemented, s)

open Wrong in
theorem mergeTells_refuted : ¬MergeTells := fun h =>
  differ (h W0 200 100 401 s0 (.out 9) (note 4 401 0 s0) rfl).1 (by decide +kernel)
open Wrong in
/-- update() alone hides the exception too. -/
theorem update_hides : update_ W0 100 401 s0 ≠ (.error (.out 9), note 4 401 0 s0) := fun h => differ h (by decide +kernel)
open Wrong in
theorem orRefuses_refuted : ¬OrRefuses := fun h =>
  differ (h W0 3 200 s0 ⟨by decide, by decide⟩) (by decide +kernel)
end PyLean.CoreLibs.Flp
