import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Cod.WrongCod

/-! Lib/_threading_local.py: wrong functions that the laws of Lcl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- self is .obj 5, and the thread has its dict already. -/
def lclW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("key", .ok (st "k")), ("dicts", o 20), ("__dict__", o 21), ("localargs", .ok (V.list [V.list [st "p"], dictOf [(st "q", .int 1)]])), ("locallock", o 22), ("__init__", o 23), ("__class__", o 24), ("__name__", .ok (st "local"))])
  (r ++ [("id", [.ok (.int 7), .ok (.int 8)]), ("current_thread", [o 30]), ("[]", [.ok (V.list [.obj 31, .obj 32])]), ("[]=", [.ok .none]), ("del []", [.ok .none]), ("pop", [o 33]), ("ref", [o 34, o 35]), ("object.__getattribute__", [o 36, o 37]), ("get_dict", [o 38]), ("create_dict", [o 39]), ("with", [o 40]), ("with end", [.ok .none]), ("object.__setattr__", [.ok .none, .ok .none]), ("object.__delattr__", [.ok .none]), ("body", [o 41]), ("object.__new__", [o 42]), ("_localimpl", [o 43]), ("RLock", [o 44]), ("", [.ok .none])])
/-- The thread has no dict yet. -/
def lclNone : World := lclW [("get_dict", [oops "KeyError" ["LookupError"]])]
/-- create_dict() with the defaults f k i of its two functions, which ask the other reference when x is true; then one of them is called -/
def lclMade (f : V → V → V × V) (x : Bool) (o : V) (b : Option Bool) : L V := do
  let d ← lift (newM 0 (dictOf [])); let k ← rd o "key"; let t ← fn "current_thread"; let i ← fn "id" [t]
  let u ← fn "ref" [o, lclHeld "local_deleted" (f k i).1]; let v ← fn "ref" [t, lclHeld "thread_deleted" (f k i).2]
  let q ← rd t "__dict__"; let _ ← lift (itemSet q k u); let q ← rd o "dicts"; let _ ← lift (itemSet q i (V.list [v, d]))
  match b with
  | none => return d
  | some true => lclLocalGone (if x = true then u else v, (f k i).1)
  | some false => lclThreadGone (if x = true then v else u, (f k i).2)
/-- What the functions of ref() are called for is still there. -/
def lclAlive : World := lclW [("", [o 50])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
