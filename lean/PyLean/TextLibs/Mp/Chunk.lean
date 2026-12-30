import PyLean.TextLibs.Mp.Wrong

/-! Lib/multiprocessing/pool.py, CPython 3.15.2: a MapResult for a chunksize of 0 or less (:795-808) is ready before a piece is done -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli

/-- A new result of l > 0 calls, for any int as the chunksize, is not ready: when MapResult.__init__() gives an answer, it has not called set() of the event. (An exception for a chunksize that is no size, as Pool.imap() raises, is allowed by this.) -/
def NotReady : Prop := ∀ (pool cb eb : V) (c l : Int) (w : World) (s s' : S) (v : V), Usual w s → 0 < l → s.log = [] → mrInit pool (.int c) (.int l) cb eb w s = (.ok v, s') → ∀ x ∈ s'.log, x.fn ≠ cs "set"
/-- What came of it, and whether set() was called -/
def setCalled (r : R V) : Bool := (match r.1 with | .ok _ => true | .error _ => false) && r.2.log.any fun x => decide (x.fn = cs "set")
theorem notReady_refuted : ¬NotReady := fun L => by
  have d : setCalled (mrInit (.obj 3) (.int 0) (.int 3) (.obj 4) (.obj 5) (tell []) m0) = true := by decide +kernel
  have u : Usual (tell []) m0 := by usual
  have e : m0.log = [] := rfl
  generalize q : mrInit (.obj 3) (.int 0) (.int 3) (.obj 4) (.obj 5) (tell []) m0 = r at d
  obtain ⟨_ | v, s'⟩ := r
  · cases d
  · obtain ⟨x, m, h⟩ := List.any_eq_true.1 (show (s'.log.any fun x => decide (x.fn = cs "set")) = true from d)
    exact L _ _ _ 0 3 _ _ _ _ u (by decide) e q x m (of_decide_eq_true h)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
