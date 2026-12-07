import PyLean.Registry
import PyLean.AsyncioFut.Model

/-!
asyncio's `Future` and `Task`, both twins (`Modules/_asynciomodule.c`, `Lib/asyncio/futures.py`,
`Lib/asyncio/tasks.py`), CPython 3.15.2. Model and scope: `AsyncioFut/Model.lean`.
-/

namespace PyLean.AsyncioFut

open PyLean.Registry

def entries : List Entry := []

end PyLean.AsyncioFut
