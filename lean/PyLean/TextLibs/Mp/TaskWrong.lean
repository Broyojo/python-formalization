import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.Task
import PyLean.TextLibs.Mp.Loops

/-! The laws of Mp/Task.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

/-! ### What the wrong functions are made of. The object 0 is the list _pool with two workers, the object 1 the dict of a _PoolCache. -/
def nsw : List String := ["self._pool", "self._state", "self._ctx", "self._inqueue", "self._outqueue", "self._initializer", "self._initargs", "self._maxtasksperchild", "self._processes", "self._taskqueue", "self._change_notifier", "self._cache", "self._quick_put", "self._quick_get", "self._worker_handler", "self._task_handler", "self._result_handler", "self._terminate",
  "self.tb", "self.exc", "self.value", "self.args", "self.notifier", "object 0", "object 1", "object 2", "the missing key"]
def wS (l : List (String × V)) : S := have_ (l ++ [("self._pool", refV 0), ("object 0", V.list [.obj 20, .obj 21]), ("self._state", st "RUN"), ("self._ctx", .obj 22), ("self.Process", .obj 23), ("self._processes", .int 2), ("self._inqueue", .obj 24), ("self._outqueue", .obj 25), ("self._initializer", .none), ("self._initargs", tup []),
  ("self._maxtasksperchild", .none), ("self._wrap_exception", .bool true), ("self._taskqueue", .obj 26), ("self._change_notifier", .obj 27), ("self._cache", .obj 28), ("self._quick_put", .obj 29), ("self._quick_get", .obj 30), ("self._worker_handler", .obj 31), ("self._task_handler", .obj 32), ("self._result_handler", .obj 33), ("self._terminate", .obj 34),
  ("self.tb", st "t"), ("self.exc", st "e"), ("self.value", st "5"), ("self.args", tup []), ("self.notifier", .obj 35), ("self is", refV 1), ("object 1", dictV [(.int 1, .obj 5)]), ("the next object", .int 2), ("self.__class__.__name__", st "Sub"), ("self.__class__.__qualname__", st "A.Sub"), ("self.__class__.__module__", st "mod")])
def w0 : S := wS []
/-- A state without any attribute -/
def bare : S := have_ []
/-- The members of a list or a tuple -/
def mem (v : V) : List V := ((tupleOf v).or (listOf v)).getD []
/-- Behind m: what f makes of the answer -/
def thenGive (f : V → V) (m : M V) : M V := do let r ← m; return f r
/-- m, but the exception c has another text -/
def says (c t : String) (m : M V) : M V := tryX m [c] fun e => raise { e with text := cs t }
def inc (k : Int) : V → V | .int n => .int (n + k) | v => v
def okE (n : String) : A := .ok (exc n)
/-! ### mapstar, starmapstar and _helper_reraises_exception -/
def MapStarLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, MapStarAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem mapStarLaw : MapStarLaw mapStar := fun a _ _ _ => ⟨fun _ => mapStar_iff.2 rfl, mapStar_settled a⟩
theorem mapStar_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p 9 a w s) ≠ look nsw (mapStar 9 a w s)) (u : Usual w s := by usual) : ¬MapStarLaw p := fun L => law_wrong (fun _ _ _ => mapStar_iff) nsw w s dif ((L a w s u).1 9)
/-- The results are a tuple. -/
theorem mapStar_wrong1 : ¬MapStarLaw (fun n a => thenGive (fun r => tup (mem r)) (mapStar n a)) := mapStar_wrong (tup [.obj 1, V.list [.int 1]]) (tell [okI 7]) (w0) (by decide +kernel)
/-- Only the first iterable counts. -/
theorem mapStar_wrong2 : ¬MapStarLaw (fun n a => mapStar n (tup ((mem a).take 2))) := mapStar_wrong (tup [.obj 1, V.list [.int 1], V.list [.int 2]]) (tell [okI 7]) (w0) (by decide +kernel)
/-- The function gets the members in one tuple. -/
theorem mapStar_wrong3 : ¬MapStarLaw (fun n a => withArgs "call" (fun l => [l.headD .none, tup (l.drop 1)]) (mapStar n a)) := mapStar_wrong (tup [.obj 1, V.list [.int 1], V.list [.int 2]]) (tell [okI 7]) (w0) (by decide +kernel)
/-- An exception of the function gives an empty list. -/
theorem mapStar_wrong4 : ¬MapStarLaw (fun n a => calm "ValueError" (V.list []) (mapStar n a)) := mapStar_wrong (tup [.obj 1, V.list [.int 1]]) (tell [errG "ValueError"]) (w0) (by decide +kernel)
/-- Without an iterable the list is empty. -/
theorem mapStar_wrong5 : ¬MapStarLaw (fun n a => calm "TypeError" (V.list []) (mapStar n a)) := mapStar_wrong (tup [.obj 1]) (tell []) (w0) (by decide +kernel)
def StarMapStarLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, StarMapStarAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem starMapStarLaw : StarMapStarLaw starMapStar := fun a _ _ _ => ⟨fun _ => starMapStar_iff.2 rfl, starMapStar_settled a⟩
theorem starMapStar_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p 9 a w s) ≠ look nsw (starMapStar 9 a w s)) (u : Usual w s := by usual) : ¬StarMapStarLaw p := fun L => law_wrong (fun _ _ _ => starMapStar_iff) nsw w s dif ((L a w s u).1 9)
/-- The members are not taken apart. -/
theorem starMapStar_wrong1 : ¬StarMapStarLaw (fun n a => mapStar n a) := starMapStar_wrong (tup [.obj 1, V.list [tup [.int 1, .int 2]]]) (tell [okI 7]) (w0) (by decide +kernel)
/-- The results are a tuple. -/
theorem starMapStar_wrong2 : ¬StarMapStarLaw (fun n a => thenGive (fun r => tup (mem r)) (starMapStar n a)) := starMapStar_wrong (tup [.obj 1, V.list [tup [.int 1]]]) (tell [okI 7]) (w0) (by decide +kernel)
/-- An exception of the function gives an empty list. -/
theorem starMapStar_wrong3 : ¬StarMapStarLaw (fun n a => calm "ValueError" (V.list []) (starMapStar n a)) := starMapStar_wrong (tup [.obj 1, V.list [tup [.int 1]]]) (tell [errG "ValueError"]) (w0) (by decide +kernel)
/-- What cannot be taken apart is passed over. -/
theorem starMapStar_wrong4 : ¬StarMapStarLaw (fun n a => calm "TypeError" (V.list []) (starMapStar n a)) := starMapStar_wrong (tup [.obj 1, V.list [.int 5]]) (tell []) (w0) (by decide +kernel)
def ReraiseLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → ReraiseAt a w s (p a w s)
theorem reraiseLaw : ReraiseLaw reraise := fun _ _ _ _ => reraise_iff.2 rfl
theorem reraise_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p a w s) ≠ look nsw (reraise a w s)) (u : Usual w s := by usual) : ¬ReraiseLaw p := fun L => law_wrong (fun _ _ _ => reraise_iff) nsw w s dif (L a w s u)
/-- The exception is the answer. -/
theorem reraise_wrong1 : ¬ReraiseLaw (fun a => return a) := reraise_wrong (exc "ValueError") (tell []) (w0) (by decide +kernel)
/-- Another class -/
theorem reraise_wrong2 : ¬ReraiseLaw (fun a => tryX (reraise a) ["ValueError"] fun e => raise (builtinX "RuntimeError" [] e.text)) := reraise_wrong (exc "ValueError") (tell []) (w0) (by decide +kernel)
/-- Another text -/
theorem reraise_wrong3 : ¬ReraiseLaw (fun a => says "ValueError" "" (reraise a)) := reraise_wrong (exc "ValueError") (tell []) (w0) (by decide +kernel)
/-- What is no exception is passed over. -/
theorem reraise_wrong4 : ¬ReraiseLaw (fun a => calm "TypeError" .none (reraise a)) := reraise_wrong (.int 5) (tell []) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:47-51, 142-144 -/
def StarHere : Prop := MapStarLaw mapStar ∧ StarMapStarLaw starMapStar ∧ ReraiseLaw reraise
theorem starHere : StarHere := ⟨mapStarLaw, starMapStarLaw, reraiseLaw⟩
/-! ### The exceptions of a worker -/
def RtInitLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → RtInitAt a w s (p a w s)
theorem rtInitLaw : RtInitLaw rtInit := fun _ _ _ _ => rtInit_iff.2 rfl
theorem rtInit_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p a w s) ≠ look nsw (rtInit a w s)) (u : Usual w s := by usual) : ¬RtInitLaw p := fun L => law_wrong (fun _ _ _ => rtInit_iff) nsw w s dif (L a w s u)
/-- Nothing is kept. -/
theorem rtInit_wrong1 : ¬RtInitLaw (fun a => unsaved "self.tb" (rtInit a)) := rtInit_wrong (st "x") (tell []) (w0) (by decide +kernel)
/-- A tuple is kept. -/
theorem rtInit_wrong2 : ¬RtInitLaw (fun a => rtInit (tup [a])) := rtInit_wrong (st "x") (tell []) (w0) (by decide +kernel)
/-- The text is the answer. -/
theorem rtInit_wrong3 : ¬RtInitLaw (fun a => thenGive (fun _ => a) (rtInit a)) := rtInit_wrong (st "x") (tell []) (w0) (by decide +kernel)
def RtStrLaw (p : M V) : Prop := ∀ w s, Usual w s → RtStrAt w s (p w s)
theorem rtStrLaw : RtStrLaw rtStr := fun _ _ _ => rtStr_iff.2 rfl
theorem rtStr_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (rtStr w s)) (u : Usual w s := by usual) : ¬RtStrLaw p := fun L => law_wrong (fun _ _ _ => rtStr_iff) nsw w s dif (L w s u)
/-- An empty text -/
theorem rtStr_wrong1 : ¬RtStrLaw (return st "") := rtStr_wrong  (tell []) (w0) (by decide +kernel)
/-- The repr of the text -/
theorem rtStr_wrong2 : ¬RtStrLaw (do let t ← rtStr; let r ← reprV t; return .str r) := rtStr_wrong  (tell []) (w0) (by decide +kernel)
/-- A text for a missing one -/
theorem rtStr_wrong3 : ¬RtStrLaw (calm "AttributeError" (st "") rtStr) := rtStr_wrong  (tell []) (bare) (by decide +kernel)
def EwInitLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V) w s, Usual w s → EwInitAt a b w s (p a b w s)
theorem ewInitLaw : EwInitLaw ewInit := fun _ _ _ _ _ => ewInit_iff.2 rfl
theorem ewInit_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsw (p a b w s) ≠ look nsw (ewInit a b w s)) (u : Usual w s := by usual) : ¬EwInitLaw p := fun L => law_wrong (fun _ _ _ => ewInit_iff) nsw w s dif (L a b w s u)
/-- The text is not kept. -/
theorem ewInit_wrong1 : ¬EwInitLaw (fun a b => unsaved "self.tb" (ewInit a b)) := ewInit_wrong (exc "ValueError") (cls "traceback") (tell [okV (V.list [st "a"])]) (w0) (by decide +kernel)
/-- The exception is not kept. -/
theorem ewInit_wrong2 : ¬EwInitLaw (fun a b => unsaved "self.exc" (ewInit a b)) := ewInit_wrong (exc "ValueError") (cls "traceback") (tell [okV (V.list [st "a"])]) (w0) (by decide +kernel)
/-- The traceback is lost. -/
theorem ewInit_wrong3 : ¬EwInitLaw (fun a _ => ewInit a .none) := ewInit_wrong (exc "ValueError") (cls "traceback") (tell [okV (V.list [st "a"])]) (w0) (by decide +kernel)
/-- No quotes -/
theorem ewInit_wrong4 : ¬EwInitLaw (fun a b => thenKeep [("self.tb", st "a")] (ewInit a b)) := ewInit_wrong (exc "ValueError") (cls "traceback") (tell [okV (V.list [st "a"])]) (w0) (by decide +kernel)
/-- An error of traceback is passed over. -/
theorem ewInit_wrong5 : ¬EwInitLaw (fun a b => calm "ValueError" .none (ewInit a b)) := ewInit_wrong (exc "ValueError") (cls "traceback") (tell [errG "ValueError"]) (w0) (by decide +kernel)
def EwReduceLaw (p : M V) : Prop := ∀ w s, Usual w s → EwReduceAt w s (p w s)
theorem ewReduceLaw : EwReduceLaw ewReduce := fun _ _ _ => ewReduce_iff.2 rfl
theorem ewReduce_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (ewReduce w s)) (u : Usual w s := by usual) : ¬EwReduceLaw p := fun L => law_wrong (fun _ _ _ => ewReduce_iff) nsw w s dif (L w s u)
/-- The two change places. -/
theorem ewReduce_wrong1 : ¬EwReduceLaw (thenGive (fun r => tup [(mem r).headD .none, tup (mem ((mem r).getD 1 .none)).reverse]) ewReduce) := ewReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- The class in the place of rebuild_exc -/
theorem ewReduce_wrong2 : ¬EwReduceLaw (thenGive (fun r => tup [cls "ExceptionWithTraceback", (mem r).getD 1 .none]) ewReduce) := ewReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- The text is left out. -/
theorem ewReduce_wrong3 : ¬EwReduceLaw (thenGive (fun r => tup [cls "rebuild_exc", tup ((mem ((mem r).getD 1 .none)).take 1)]) ewReduce) := ewReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- None for a missing attribute -/
theorem ewReduce_wrong4 : ¬EwReduceLaw (calm "AttributeError" .none ewReduce) := ewReduce_wrong  (tell []) (bare) (by decide +kernel)
def RebuildExcLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V) w s, Usual w s → RebuildExcAt a b w s (p a b w s)
theorem rebuildExcLaw : RebuildExcLaw rebuildExc := fun _ _ _ _ _ => rebuildExc_iff.2 rfl
theorem rebuildExc_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsw (p a b w s) ≠ look nsw (rebuildExc a b w s)) (u : Usual w s := by usual) : ¬RebuildExcLaw p := fun L => law_wrong (fun _ _ _ => rebuildExc_iff) nsw w s dif (L a b w s u)
/-- There is no cause. -/
theorem rebuildExc_wrong1 : ¬RebuildExcLaw (fun a b => without "setattr" (rebuildExc a b)) := rebuildExc_wrong (exc "ValueError") (st "x") (tell []) (w0) (by decide +kernel)
/-- The context -/
theorem rebuildExc_wrong2 : ¬RebuildExcLaw (fun a b => withArgs "setattr" (fun l => [l.headD .none, st "__context__", l.getD 2 .none]) (rebuildExc a b)) := rebuildExc_wrong (exc "ValueError") (st "x") (tell []) (w0) (by decide +kernel)
/-- The cause is the text. -/
theorem rebuildExc_wrong3 : ¬RebuildExcLaw (fun a b => withArgs "setattr" (fun l => l.take 2 ++ [b]) (rebuildExc a b)) := rebuildExc_wrong (exc "ValueError") (st "x") (tell []) (w0) (by decide +kernel)
/-- None is the answer. -/
theorem rebuildExc_wrong4 : ¬RebuildExcLaw (fun a b => thenGive (fun _ => .none) (rebuildExc a b)) := rebuildExc_wrong (exc "ValueError") (st "x") (tell []) (w0) (by decide +kernel)
def MeInitLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V) w s, Usual w s → MeInitAt a b w s (p a b w s)
theorem meInitLaw : MeInitLaw meInit := fun _ _ _ _ _ => meInit_iff.2 rfl
theorem meInit_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsw (p a b w s) ≠ look nsw (meInit a b w s)) (u : Usual w s := by usual) : ¬MeInitLaw p := fun L => law_wrong (fun _ _ _ => meInit_iff) nsw w s dif (L a b w s u)
/-- The value itself is kept. -/
theorem meInit_wrong1 : ¬MeInitLaw (fun a b => thenKeep [("self.value", b)] (meInit a b)) := meInit_wrong (st "x") (.int 7) (tell []) (w0) (by decide +kernel)
/-- The two change places. -/
theorem meInit_wrong2 : ¬MeInitLaw (fun a b => meInit b a) := meInit_wrong (st "x") (.int 7) (tell []) (w0) (by decide +kernel)
/-- The args are not set. -/
theorem meInit_wrong3 : ¬MeInitLaw (fun a b => unsaved "self.args" (meInit a b)) := meInit_wrong (st "x") (.int 7) (tell []) (w0) (by decide +kernel)
/-- An exception of repr is passed over. -/
theorem meInit_wrong4 : ¬MeInitLaw (fun a b => calm "ValueError" .none (meInit a b)) := meInit_wrong (.obj 1) (.int 7) (tell [errG "ValueError"]) (w0) (by decide +kernel)
def MeStrLaw (p : M V) : Prop := ∀ w s, Usual w s → MeStrAt w s (p w s)
theorem meStrLaw : MeStrLaw meStr := fun _ _ _ => meStr_iff.2 rfl
theorem meStr_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (meStr w s)) (u : Usual w s := by usual) : ¬MeStrLaw p := fun L => law_wrong (fun _ _ _ => meStr_iff) nsw w s dif (L w s u)
/-- The two change places. -/
theorem meStr_wrong1 : ¬MeStrLaw (seen "self.value" (st "e") (seen "self.exc" (st "5") meStr)) := meStr_wrong  (tell []) (w0) (by decide +kernel)
/-- The value only -/
theorem meStr_wrong2 : ¬MeStrLaw (ownA "self.value" "MaybeEncodingError") := meStr_wrong  (tell []) (w0) (by decide +kernel)
/-- A text for a missing one -/
theorem meStr_wrong3 : ¬MeStrLaw (calm "AttributeError" (st "") meStr) := meStr_wrong  (tell []) (bare) (by decide +kernel)
def MeReprLaw (p : M V) : Prop := ∀ w s, Usual w s → MeReprAt w s (p w s)
theorem meReprLaw : MeReprLaw meRepr := fun _ _ _ => meRepr_iff.2 rfl
theorem meRepr_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (meRepr w s)) (u : Usual w s := by usual) : ¬MeReprLaw p := fun L => law_wrong (fun _ _ _ => meRepr_iff) nsw w s dif (L w s u)
/-- The name of this class for a subclass too -/
theorem meRepr_wrong1 : ¬MeReprLaw (seen "self.__class__.__name__" (st "MaybeEncodingError") meRepr) := meRepr_wrong  (tell [okS "m"]) (w0) (by decide +kernel)
/-- The text of str() -/
theorem meRepr_wrong2 : ¬MeReprLaw (call "str" [cls "self"]) := meRepr_wrong  (tell [okS "m"]) (w0) (by decide +kernel)
/-- An exception of str() is passed over. -/
theorem meRepr_wrong3 : ¬MeReprLaw (calm "ValueError" (st "<Sub>") meRepr) := meRepr_wrong  (tell [errG "ValueError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:57-94 -/
def RemoteHere : Prop := RtInitLaw rtInit ∧ RtStrLaw rtStr ∧ EwInitLaw ewInit ∧ EwReduceLaw ewReduce ∧ RebuildExcLaw rebuildExc ∧ MeInitLaw meInit ∧ MeStrLaw meStr ∧ MeReprLaw meRepr
theorem remoteHere : RemoteHere := ⟨rtInitLaw, rtStrLaw, ewInitLaw, ewReduceLaw, rebuildExcLaw, meInitLaw, meStrLaw, meReprLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
