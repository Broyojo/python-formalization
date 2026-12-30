import PyLean.TextLibs.Mp.Result
import PyLean.TextLibs.Gw.Wrong
import PyLean.TextLibs.Sx.Usual

/-! The laws of Mp/Result.lean for any function, and wrong functions that they refute -/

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

/-! ### What the wrong functions are made of. The object 0 is the dict _unsorted. -/
def nsb : List String := ["self._pool", "self._event", "self._job", "self._cache", "self._callback", "self._error_callback", "self._success", "self._value", "self._chunksize", "self._number_left", "self._cond", "self._items", "self._index", "self._length", "self._unsorted", "object 0", "object 1", "the missing key"]
def okV (v : V) : A := .ok v
def okI (i : Int) : A := .ok (.int i)
/-- (ok, value) -/
def two (a b : V) : V := Dt.tupleV [a, b]
def ab : V := V.list [st "a", st "b"]
/-- The exception n("m") as a value -/
def exc (n : String) : V := excV (builtinX n [] (cs "m"))
def mpS (l : List (String × V)) : S := have_ (l ++ [("self._pool", .obj 10), ("self._event", .obj 11), ("self._job", .int 5), ("self._cache", .obj 12), ("self._callback", .obj 13), ("self._error_callback", .obj 14), ("self._success", .bool true), ("self._value", V.list [.none, .none, .none, .none]),
  ("self._chunksize", .int 2), ("self._number_left", .int 2), ("self._cond", .obj 15), ("self._items", .obj 16), ("self._index", .int 1), ("self._length", .none), ("self._unsorted", refV 0), ("object 0", dictV [(.int 2, two (.bool true) (st "c"))]), ("job_counter", .obj 17), ("the next object", .int 1)])
def m0 : S := mpS []
def failed : S := mpS [("self._success", .bool false), ("self._value", exc "ValueError")]
def lastOne : S := mpS [("self._number_left", .int 1)]
/-- An answer as True or False -/
def asBool (m : M V) : M V := do let r ← m; ifV r (return .bool true) (return .bool false)
def ArInitLaw (p : V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V), ∀ w s, Usual w s → ArInitAt a b c w s (p a b c w s)
theorem arInitLaw : ArInitLaw arInit := fun _ _ _ _ _ _ => arInit_iff.2 rfl
theorem arInit_wrong {p : V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsb (p a b c w s) ≠ look nsb (arInit a b c w s)) (u : Usual w s := by usual) : ¬ArInitLaw p := fun L => law_wrong (fun _ _ _ => arInit_iff) nsb w s dif (L a b c w s u)
/-- The callbacks change places. -/
theorem arInit_wrong1 : ¬ArInitLaw (fun a b c => arInit a c b) := arInit_wrong (.obj 3) (.obj 4) (.obj 5) (tell [ob 1, okI 7, ob 2]) m0 (by decide +kernel)
/-- The job is not in the cache. -/
theorem arInit_wrong2 : ¬ArInitLaw (fun a b c => without "[]=" (arInit a b c)) := arInit_wrong (.obj 3) (.obj 4) (.obj 5) (tell [ob 1, okI 7, ob 2]) m0 (by decide +kernel)
/-- The event is one that was there. -/
theorem arInit_wrong3 : ¬ArInitLaw (fun a b c => thenKeep [("self._event", .obj 11)] (arInit a b c)) := arInit_wrong (.obj 3) (.obj 4) (.obj 5) (tell [ob 1, okI 7, ob 2]) m0 (by decide +kernel)
/-- The pool is not kept. -/
theorem arInit_wrong4 : ¬ArInitLaw (fun a b c => thenKeep [("self._pool", .none)] (arInit a b c)) := arInit_wrong (.obj 3) (.obj 4) (.obj 5) (tell [ob 1, okI 7, ob 2]) m0 (by decide +kernel)
def ArReadyLaw (p : M V) : Prop := ∀ w s, Usual w s → ArReadyAt  w s (p  w s)
theorem arReadyLaw : ArReadyLaw arReady := fun _ _ _ => arReady_iff.2 rfl
theorem arReady_wrong {p : M V}  (w : World) (s : S) (dif : look nsb (p  w s) ≠ look nsb (arReady  w s)) (u : Usual w s := by usual) : ¬ArReadyLaw p := fun L => law_wrong (fun _ _ _ => arReady_iff) nsb w s dif (L  w s u)
/-- Whether it was a success -/
theorem arReady_wrong1 : ¬ArReadyLaw (ownA "self._success" "ApplyResult") := arReady_wrong (tell [no_]) m0 (by decide +kernel)
/-- True or False -/
theorem arReady_wrong2 : ¬ArReadyLaw (asBool arReady) := arReady_wrong (tell [ob 5]) m0 (by decide +kernel)
/-- An error means no. -/
theorem arReady_wrong3 : ¬ArReadyLaw (calm "ValueError" (.bool false) arReady) := arReady_wrong (tell [errG "ValueError"]) m0 (by decide +kernel)
def ArSuccessfulLaw (p : M V) : Prop := ∀ w s, Usual w s → ArSuccessfulAt  w s (p  w s)
theorem arSuccessfulLaw : ArSuccessfulLaw arSuccessful := fun _ _ _ => arSuccessful_iff.2 rfl
theorem arSuccessful_wrong {p : M V}  (w : World) (s : S) (dif : look nsb (p  w s) ≠ look nsb (arSuccessful  w s)) (u : Usual w s := by usual) : ¬ArSuccessfulLaw p := fun L => law_wrong (fun _ _ _ => arSuccessful_iff) nsb w s dif (L  w s u)
/-- False before the end -/
theorem arSuccessful_wrong1 : ¬ArSuccessfulLaw (calm "ValueError" (.bool false) arSuccessful) := arSuccessful_wrong (tell [no_, okS "<r>"]) m0 (by decide +kernel)
/-- True or False -/
theorem arSuccessful_wrong2 : ¬ArSuccessfulLaw (asBool arSuccessful) := arSuccessful_wrong (tell [yes_]) (mpS [("self._success", .obj 5)]) (by decide +kernel)
/-- Another text -/
theorem arSuccessful_wrong3 : ¬ArSuccessfulLaw (tryX arSuccessful ["ValueError"] fun _ => raise (builtinX "ValueError" [] (cs "not ready"))) := arSuccessful_wrong (tell [no_, okS "<r>"]) m0 (by decide +kernel)
/-- It is not asked whether it is ready. -/
theorem arSuccessful_wrong4 : ¬ArSuccessfulLaw (ownA "self._success" "ApplyResult") := arSuccessful_wrong (tell [no_, okS "<r>"]) m0 (by decide +kernel)
def ArWaitLaw (p : O → M V) : Prop := ∀ (a : O), ∀ w s, Usual w s → ArWaitAt a w s (p a w s)
theorem arWaitLaw : ArWaitLaw arWait := fun _ _ _ _ => arWait_iff.2 rfl
theorem arWait_wrong {p : O → M V} (a : O) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (arWait a w s)) (u : Usual w s := by usual) : ¬ArWaitLaw p := fun L => law_wrong (fun _ _ _ => arWait_iff) nsb w s dif (L a w s u)
/-- The answer of the wait of the event -/
theorem arWait_wrong1 : ¬ArWaitLaw (fun a => do let e ← ownA "self._event" "ApplyResult"; method "wait" e [a.getD .none]) := arWait_wrong none (tell [yes_]) m0 (by decide +kernel)
/-- No waiting when there is no time given -/
theorem arWait_wrong2 : ¬ArWaitLaw (fun a => arWait (some (a.getD (.int 0)))) := arWait_wrong none (tell []) m0 (by decide +kernel)
/-- The time is lost. -/
theorem arWait_wrong3 : ¬ArWaitLaw (fun _ => arWait none) := arWait_wrong (some (.int 5)) (tell []) m0 (by decide +kernel)
def ArGetLaw (p : O → M V) : Prop := ∀ (a : O), ∀ w s, Usual w s → ArGetAt a w s (p a w s)
theorem arGetLaw : ArGetLaw arGet := fun _ _ _ _ => arGet_iff.2 rfl
theorem arGet_wrong {p : O → M V} (a : O) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (arGet a w s)) (u : Usual w s := by usual) : ¬ArGetLaw p := fun L => law_wrong (fun _ _ _ => arGet_iff) nsb w s dif (L a w s u)
/-- The exception is an answer. -/
theorem arGet_wrong1 : ¬ArGetLaw (fun a => tryX (arGet a) ["ValueError"] fun e => return excV e) := arGet_wrong none (tell [okN, yes_]) failed (by decide +kernel)
/-- The TimeoutError of Python -/
theorem arGet_wrong2 : ¬ArGetLaw (fun a => tryX (arGet a) ["TimeoutError"] fun _ => raise (builtinX "TimeoutError" ["OSError"])) := arGet_wrong none (tell [okN, no_]) m0 (by decide +kernel)
/-- The time is lost. -/
theorem arGet_wrong3 : ¬ArGetLaw (fun _ => arGet none) := arGet_wrong (some (.int 5)) (tell [okN, yes_]) m0 (by decide +kernel)
/-- It does not wait. -/
theorem arGet_wrong4 : ¬ArGetLaw (fun a => without "self.wait" (arGet a)) := arGet_wrong none (tell [okN, yes_]) m0 (by decide +kernel)
/-- None before the end -/
theorem arGet_wrong5 : ¬ArGetLaw (fun a => calm "TimeoutError" .none (arGet a)) := arGet_wrong none (tell [okN, no_]) m0 (by decide +kernel)
/-- A list of a list of texts and a text is raised as if it were an exception. -/
theorem arGet_wrong6 : ¬ArGetLaw (fun a => tryX (arGet a) ["TypeError"] fun _ => raise ⟨[cs "a"], cs "b"⟩) := arGet_wrong none (tell [okN, yes_]) (mpS [("self._success", .bool false), ("self._value", V.list [V.list [st "a"], st "b"])]) (by decide +kernel)
def ArSetLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → ArSetAt a b w s (p a b w s)
theorem arSetLaw : ArSetLaw arSet := fun _ _ _ _ _ => arSet_iff.2 rfl
theorem arSet_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsb (p a b w s) ≠ look nsb (arSet a b w s)) (u : Usual w s := by usual) : ¬ArSetLaw p := fun L => law_wrong (fun _ _ _ => arSet_iff) nsb w s dif (L a b w s u)
/-- The callback for a failure too -/
theorem arSet_wrong1 : ¬ArSetLaw (fun a b => do let r ← arSet a b; let _ ← tellIf "self._callback"; return r) := arSet_wrong (.int 0) (two (.bool false) (exc "ValueError")) (tell [yes_, yes_]) m0 (by decide +kernel)
/-- The callback gets no value. -/
theorem arSet_wrong2 : ¬ArSetLaw (fun a b => withArgs "call" (fun l => l.take 1) (arSet a b)) := arSet_wrong (.int 0) (two (.bool true) (st "v")) (tell [yes_]) m0 (by decide +kernel)
/-- The pool is kept. -/
theorem arSet_wrong3 : ¬ArSetLaw (fun a b => unsaved "self._pool" (arSet a b)) := arSet_wrong (.int 0) (two (.bool true) (st "v")) (tell [yes_]) m0 (by decide +kernel)
/-- The job stays in the cache. -/
theorem arSet_wrong4 : ¬ArSetLaw (fun a b => without "del[]" (arSet a b)) := arSet_wrong (.int 0) (two (.bool true) (st "v")) (tell [yes_]) m0 (by decide +kernel)
/-- An exception of the callback is passed over. -/
theorem arSet_wrong5 : ¬ArSetLaw (fun a b => calm "ValueError" .none (arSet a b)) := arSet_wrong (.int 0) (two (.bool true) (st "v")) (tell [yes_, errG "ValueError"]) m0 (by decide +kernel)
/-- The one who waits is not told. -/
theorem arSet_wrong6 : ¬ArSetLaw (fun a b => without "set" (arSet a b)) := arSet_wrong (.int 0) (two (.bool true) (st "v")) (tell [yes_]) m0 (by decide +kernel)
/-- The error callback has the place of the other. -/
theorem arSet_wrong7 : ¬ArSetLaw (fun a b => do let f ← ownA "self._callback" "ApplyResult"; let g ← ownA "self._error_callback" "ApplyResult"; seen "self._callback" g (seen "self._error_callback" f (arSet a b))) := arSet_wrong (.int 0) (two (.bool false) (exc "ValueError")) (tell [yes_, yes_]) m0 (by decide +kernel)
def MrInitLaw (p : V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V), ∀ w s, Usual w s → MrInitAt a b c d e w s (p a b c d e w s)
theorem mrInitLaw : MrInitLaw mrInit := fun _ _ _ _ _ _ _ _ => mrInit_iff.2 rfl
theorem mrInit_wrong {p : V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (w : World) (s : S) (dif : look nsb (p a b c d e w s) ≠ look nsb (mrInit a b c d e w s)) (u : Usual w s := by usual) : ¬MrInitLaw p := fun L => law_wrong (fun _ _ _ => mrInit_iff) nsb w s dif (L a b c d e w s u)
/-- Whole pieces only -/
theorem mrInit_wrong1 : ¬MrInitLaw (fun a b c d e => thenKeep [("self._number_left", .int 2)] (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 2) (.int 5) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- One piece more -/
theorem mrInit_wrong2 : ¬MrInitLaw (fun a b c d e => thenKeep [("self._number_left", .int 3)] (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 2) (.int 4) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- Nobody is told that nothing is to be done. -/
theorem mrInit_wrong3 : ¬MrInitLaw (fun a b c d e => without "set" (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 0) (.int 0) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- A job without pieces stays in the cache. -/
theorem mrInit_wrong4 : ¬MrInitLaw (fun a b c d e => without "del[]" (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 0) (.int 0) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- The error callback is lost. -/
theorem mrInit_wrong5 : ¬MrInitLaw (fun a b c d e => noKw "ApplyResult.__init__" (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 2) (.int 4) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- An empty list -/
theorem mrInit_wrong6 : ¬MrInitLaw (fun a b c d e => thenKeep [("self._value", V.list [])] (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 2) (.int 4) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
/-- The number of the items -/
theorem mrInit_wrong7 : ¬MrInitLaw (fun a b c d e => thenKeep [("self._number_left", c)] (mrInit a b c d e)) := mrInit_wrong (.obj 3) (.int 2) (.int 4) (.obj 4) (.obj 5) (tell []) m0 (by decide +kernel)
def MrSetLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → MrSetAt a b w s (p a b w s)
theorem mrSetLaw : MrSetLaw mrSet := fun _ _ _ _ _ => mrSet_iff.2 rfl
theorem mrSet_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsb (p a b w s) ≠ look nsb (mrSet a b w s)) (u : Usual w s := by usual) : ¬MrSetLaw p := fun L => law_wrong (fun _ _ _ => mrSet_iff) nsb w s dif (L a b w s u)
/-- Each piece goes to the beginning. -/
theorem mrSet_wrong1 : ¬MrSetLaw (fun _ b => mrSet (.int 0) b) := mrSet_wrong (.int 1) (two (.bool true) ab) (tell []) m0 (by decide +kernel)
/-- The callback is told of each piece. -/
theorem mrSet_wrong2 : ¬MrSetLaw (fun a b => do let r ← mrSet a b; let _ ← tellIf "self._callback"; return r) := mrSet_wrong (.int 1) (two (.bool true) ab) (tell []) m0 (by decide +kernel)
/-- The last exception is kept. -/
theorem mrSet_wrong3 : ¬MrSetLaw (fun a b => thenKeep [("self._value", exc "OSError")] (mrSet a b)) := mrSet_wrong (.int 1) (two (.bool false) (exc "OSError")) (tell []) failed (by decide +kernel)
/-- The job ends with the first exception. -/
theorem mrSet_wrong4 : ¬MrSetLaw (fun a b => do let _ ← mrSet a b; endJob false) := mrSet_wrong (.int 1) (two (.bool false) (exc "OSError")) (tell []) m0 (by decide +kernel)
/-- The pool is kept. -/
theorem mrSet_wrong5 : ¬MrSetLaw (fun a b => unsaved "self._pool" (mrSet a b)) := mrSet_wrong (.int 1) (two (.bool true) ab) (tell [yes_]) lastOne (by decide +kernel)
/-- The pieces are not counted. -/
theorem mrSet_wrong6 : ¬MrSetLaw (fun a b => unsaved "self._number_left" (mrSet a b)) := mrSet_wrong (.int 1) (two (.bool true) ab) (tell []) m0 (by decide +kernel)
/-- The callback for a success after a failure -/
theorem mrSet_wrong7 : ¬MrSetLaw (fun a b => do let f ← ownA "self._callback" "ApplyResult"; seen "self._error_callback" f (mrSet a b)) := mrSet_wrong (.int 1) (two (.bool true) ab) (tell [yes_]) (mpS [("self._number_left", .int 1), ("self._success", .bool false), ("self._value", exc "ValueError")]) (by decide +kernel)
/-- A piece that is a list of a list of texts and a text is no exception: it is not refused. -/
theorem mrSet_wrong8 : ¬MrSetLaw (fun a b => if b = two (.bool true) (V.list [V.list [st "a"], st "b"]) then raise noAssign else mrSet a b) := mrSet_wrong (.int 0) (two (.bool true) (V.list [V.list [st "a"], st "b"])) (tell []) m0 (by decide +kernel)
def ImInitLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → ImInitAt a w s (p a w s)
theorem imInitLaw : ImInitLaw imInit := fun _ _ _ _ => imInit_iff.2 rfl
theorem imInit_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (imInit a w s)) (u : Usual w s := by usual) : ¬ImInitLaw p := fun L => law_wrong (fun _ _ _ => imInit_iff) nsb w s dif (L a w s u)
/-- The length is 0. -/
theorem imInit_wrong1 : ¬ImInitLaw (fun a => thenKeep [("self._length", .int 0)] (imInit a)) := imInit_wrong (.obj 3) (tell [ob 1, ob 2, okI 7, ob 4, ob 5]) m0 (by decide +kernel)
/-- The numbers begin with 1. -/
theorem imInit_wrong2 : ¬ImInitLaw (fun a => thenKeep [("self._index", .int 1)] (imInit a)) := imInit_wrong (.obj 3) (tell [ob 1, ob 2, okI 7, ob 4, ob 5]) m0 (by decide +kernel)
/-- The job is not in the cache. -/
theorem imInit_wrong3 : ¬ImInitLaw (fun a => without "[]=" (imInit a)) := imInit_wrong (.obj 3) (tell [ob 1, ob 2, okI 7, ob 4, ob 5]) m0 (by decide +kernel)
/-- The condition makes a lock of its own. -/
theorem imInit_wrong4 : ¬ImInitLaw (fun a => withArgs "threading.Condition" (fun _ => []) (imInit a)) := imInit_wrong (.obj 3) (tell [ob 1, ob 2, okI 7, ob 4, ob 5]) m0 (by decide +kernel)
/-- _unsorted is a dict that was there. -/
theorem imInit_wrong5 : ¬ImInitLaw (fun a => thenKeep [("self._unsorted", refV 0)] (imInit a)) := imInit_wrong (.obj 3) (tell [ob 1, ob 2, okI 7, ob 4, ob 5]) m0 (by decide +kernel)
def ImIterLaw (p : M V) : Prop := ∀ w s, Usual w s → ImIterAt  w s (p  w s)
theorem imIterLaw : ImIterLaw imIter := fun _ _ _ => imIter_iff.2 rfl
theorem imIter_wrong {p : M V}  (w : World) (s : S) (dif : look nsb (p  w s) ≠ look nsb (imIter  w s)) (u : Usual w s := by usual) : ¬ImIterLaw p := fun L => law_wrong (fun _ _ _ => imIter_iff) nsb w s dif (L  w s u)
/-- Another iterator -/
theorem imIter_wrong1 : ¬ImIterLaw (call "iter" [cls "self"]) := imIter_wrong (tell []) m0 (by decide +kernel)
/-- The deque -/
theorem imIter_wrong2 : ¬ImIterLaw (ownA "self._items" "IMapIterator") := imIter_wrong (tell []) m0 (by decide +kernel)
/-- The numbers begin anew. -/
theorem imIter_wrong3 : ¬ImIterLaw (thenKeep [("self._index", .int 0)] imIter) := imIter_wrong (tell []) m0 (by decide +kernel)
def ImNextLaw (p : O → M V) : Prop := ∀ (a : O), ∀ w s, Usual w s → ImNextAt a w s (p a w s)
theorem imNextLaw : ImNextLaw imNext := fun _ _ _ _ => imNext_iff.2 rfl
theorem imNext_wrong {p : O → M V} (a : O) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (imNext a w s)) (u : Usual w s := by usual) : ¬ImNextLaw p := fun L => law_wrong (fun _ _ _ => imNext_iff) nsb w s dif (L a w s u)
/-- It waits although there is an item. -/
theorem imNext_wrong1 : ¬ImNextLaw (fun a => do let r ← imNext a; let _ ← method "wait" (.obj 15) [.none]; return r) := imNext_wrong none (tell [okN, okV (two (.bool true) (st "a"))]) m0 (by decide +kernel)
/-- It waits for as long as it takes. -/
theorem imNext_wrong2 : ¬ImNextLaw (fun a => tryX (imNext a) ["TimeoutError"] fun _ => imNext a) := imNext_wrong (some (.int 5)) (tell [okN, errG "IndexError", okN, errG "IndexError"]) m0 (by decide +kernel)
/-- None at the end -/
theorem imNext_wrong3 : ¬ImNextLaw (fun a => calm "StopIteration" .none (imNext a)) := imNext_wrong none (tell [okN, errG "IndexError"]) (mpS [("self._length", .int 1)]) (by decide +kernel)
/-- The pool is kept at the end. -/
theorem imNext_wrong4 : ¬ImNextLaw (fun a => unsaved "self._pool" (imNext a)) := imNext_wrong none (tell [okN, errG "IndexError"]) (mpS [("self._length", .int 1)]) (by decide +kernel)
/-- The time is lost. -/
theorem imNext_wrong5 : ¬ImNextLaw (fun _ => imNext none) := imNext_wrong (some (.int 5)) (tell [okN, errG "IndexError", okN, errG "IndexError"]) m0 (by decide +kernel)
/-- An exception is an item. -/
theorem imNext_wrong6 : ¬ImNextLaw (fun a => tryX (imNext a) ["ValueError"] fun e => return excV e) := imNext_wrong none (tell [okN, okV (two (.bool false) (exc "ValueError"))]) m0 (by decide +kernel)
/-- The TimeoutError of Python -/
theorem imNext_wrong7 : ¬ImNextLaw (fun a => tryX (imNext a) ["TimeoutError"] fun _ => raise (builtinX "TimeoutError" ["OSError"])) := imNext_wrong none (tell [okN, errG "IndexError", okN, errG "IndexError"]) m0 (by decide +kernel)
def ImSetLaw (p : Nat → V → V → M V) : Prop := ∀ (a : V) (b : V), (∀ n w s, Usual w s → ImSetAt n a b w s (p n a b w s)) ∧ Settled fun n => p n a b
theorem imSetLaw : ImSetLaw imSet := fun _ _ => ⟨fun _ _ _ _ => imSet_iff.2 rfl, imSet_settled _ _⟩
theorem imSet_wrong {p : Nat → V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsb (p 9 a b w s) ≠ look nsb (imSet 9 a b w s)) (u : Usual w s := by usual) : ¬ImSetLaw p := fun L => law_wrong (fun _ _ _ => imSet_iff) nsb w s dif ((L a b).1 9 w s u)
/-- The items that have waited go on waiting. -/
theorem imSet_wrong1 : ¬ImSetLaw (fun n a b => thenKeep [("self._index", .int 2)] (imSet n a b)) := imSet_wrong (.int 1) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- An item goes to the others as it comes. -/
theorem imSet_wrong2 : ¬ImSetLaw (fun _ a b => iuSet a b) := imSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- The one who waits is not told. -/
theorem imSet_wrong3 : ¬ImSetLaw (fun n a b => without "notify" (imSet n a b)) := imSet_wrong (.int 1) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- The pool is kept. -/
theorem imSet_wrong4 : ¬ImSetLaw (fun n a b => unsaved "self._pool" (imSet n a b)) := imSet_wrong (.int 1) (two (.bool true) (st "v")) (tell []) (mpS [("self._length", .int 3)]) (by decide +kernel)
/-- What was taken from unsorted stays there. -/
theorem imSet_wrong5 : ¬ImSetLaw (fun n a b => unsaved "object 0" (imSet n a b)) := imSet_wrong (.int 1) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- The one who waits is told of an item that comes too early. -/
theorem imSet_wrong6 : ¬ImSetLaw (fun n a b => do let r ← imSet n a b; let _ ← wake; return r) := imSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
def ImLenLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → ImLenAt a w s (p a w s)
theorem imLenLaw : ImLenLaw imLen := fun _ _ _ _ => imLen_iff.2 rfl
theorem imLen_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (imLen a w s)) (u : Usual w s := by usual) : ¬ImLenLaw p := fun L => law_wrong (fun _ _ _ => imLen_iff) nsb w s dif (L a w s u)
/-- The one who waits is not told. -/
theorem imLen_wrong1 : ¬ImLenLaw (fun a => without "notify" (imLen a)) := imLen_wrong (.int 1) (tell []) m0 (by decide +kernel)
/-- The pool is kept. -/
theorem imLen_wrong2 : ¬ImLenLaw (fun a => unsaved "self._pool" (imLen a)) := imLen_wrong (.int 1) (tell []) m0 (by decide +kernel)
/-- The length is not kept. -/
theorem imLen_wrong3 : ¬ImLenLaw (fun a => unsaved "self._length" (imLen a)) := imLen_wrong (.int 5) (tell []) m0 (by decide +kernel)
/-- The job ends in any case. -/
theorem imLen_wrong4 : ¬ImLenLaw (fun a => do let _ ← imLen a; imEnd) := imLen_wrong (.int 5) (tell []) m0 (by decide +kernel)
def IuSetLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → IuSetAt a b w s (p a b w s)
theorem iuSetLaw : IuSetLaw iuSet := fun _ _ _ _ _ => iuSet_iff.2 rfl
theorem iuSet_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsb (p a b w s) ≠ look nsb (iuSet a b w s)) (u : Usual w s := by usual) : ¬IuSetLaw p := fun L => law_wrong (fun _ _ _ => iuSet_iff) nsb w s dif (L a b w s u)
/-- In the order of the numbers -/
theorem iuSet_wrong1 : ¬IuSetLaw (fun a b => imSet 9 a b) := iuSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- The one who waits is not told. -/
theorem iuSet_wrong2 : ¬IuSetLaw (fun a b => without "notify" (iuSet a b)) := iuSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- The pool is kept. -/
theorem iuSet_wrong3 : ¬IuSetLaw (fun a b => unsaved "self._pool" (iuSet a b)) := iuSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) (mpS [("self._length", .int 2)]) (by decide +kernel)
/-- index is the number behind the item. -/
theorem iuSet_wrong4 : ¬IuSetLaw (fun a b => thenKeep [("self._index", .int 4)] (iuSet a b)) := iuSet_wrong (.int 3) (two (.bool true) (st "v")) (tell []) m0 (by decide +kernel)
/-- ApplyResult -/
def ApplyHere : Prop := ArInitLaw arInit ∧ ArReadyLaw arReady ∧ ArSuccessfulLaw arSuccessful ∧ ArWaitLaw arWait ∧ ArGetLaw arGet ∧ ArSetLaw arSet
theorem applyHere : ApplyHere := ⟨arInitLaw, arReadyLaw, arSuccessfulLaw, arWaitLaw, arGetLaw, arSetLaw⟩
/-- MapResult -/
def MapHere : Prop := MrInitLaw mrInit ∧ MrSetLaw mrSet
theorem mapHere : MapHere := ⟨mrInitLaw, mrSetLaw⟩
/-- IMapIterator and IMapUnorderedIterator -/
def ImapHere : Prop := ImInitLaw imInit ∧ ImIterLaw imIter ∧ ImNextLaw imNext ∧ ImSetLaw imSet ∧ ImLenLaw imLen ∧ IuSetLaw iuSet
theorem imapHere : ImapHere := ⟨imInitLaw, imIterLaw, imNextLaw, imSetLaw, imLenLaw, iuSetLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
