import PyLean.Core

/-!
The methods and properties of `types._GeneratorWrapper` that delegate to the wrapped object (Lib/types.py:265-288 and
:297-298, CPython 3.15.2). `G` is the state of the wrapped object and `V` the universe of values. The other bodies of
Lib/types.py, `__init__`, `cr_state` and `__iter__` among them, are in `Eff.lean`.
-/

namespace PyLean.CoreLibs.Misc.Types

open PyLean

/-! ### `_GeneratorWrapper` -/

/-- What `_GeneratorWrapper` delegates to. `G` is the state of the wrapped object. -/
structure GenObj (G V : Type) where
  send : G → V → G × Py V
  throw : G → V → List V → G × Py V
  close : G → G × Py V
  next : G → G × Py V
  /-- The attribute reads. The object can be of any generator-like class, so a read can run code and give any object. -/
  giCode : G → G × Py V
  giFrame : G → G × Py V
  giRunning : G → G × Py V
  giYieldfrom : G → G × Py V
  giSuspended : G → G × Py V
  giState : G → G × Py V

/-- A `_GeneratorWrapper`, as far as these methods use it: `self.__wrapped`. -/
structure Wrapper (G : Type) where
  wrapped : G

variable {G V : Type}

/-- `_GeneratorWrapper.send`, Lib/types.py:265-266. -/
def Wrapper.send (o : GenObj G V) (w : Wrapper G) (val : V) : Wrapper G × Py V :=
  let (g, r) := o.send w.wrapped val
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.throw`, Lib/types.py:267-268. -/
def Wrapper.throw (o : GenObj G V) (w : Wrapper G) (tp : V) (rest : List V) : Wrapper G × Py V :=
  let (g, r) := o.throw w.wrapped tp rest
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.close`, Lib/types.py:269-270. -/
def Wrapper.close (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.close w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.__next__`, Lib/types.py:297-298. -/
def Wrapper.next (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.next w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_code`, Lib/types.py:272-273. -/
def Wrapper.giCode (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giCode w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_frame`, Lib/types.py:275-276. -/
def Wrapper.giFrame (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giFrame w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_running`, Lib/types.py:278-279. -/
def Wrapper.giRunning (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giRunning w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_yieldfrom`, Lib/types.py:281-282. -/
def Wrapper.giYieldfrom (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giYieldfrom w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_suspended`, Lib/types.py:284-285. -/
def Wrapper.giSuspended (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giSuspended w.wrapped
  ({ w with wrapped := g }, r)

/-- `_GeneratorWrapper.gi_state`, Lib/types.py:287-288. -/
def Wrapper.giState (o : GenObj G V) (w : Wrapper G) : Wrapper G × Py V :=
  let (g, r) := o.giState w.wrapped
  ({ w with wrapped := g }, r)

end PyLean.CoreLibs.Misc.Types
