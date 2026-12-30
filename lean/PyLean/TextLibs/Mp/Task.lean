import PyLean.TextLibs.Mp.Result

/-! Lib/multiprocessing/pool.py: mapstar, starmapstar, the classes of the exceptions, _helper_reraises_exception -/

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

/-! ### What the functions share -/
/-- The members of v, as `f(*v)` and `tuple(v)` take them; x is the exception for a value that has none. An object is asked for an iterator and this for the next one, n times at most. -/
def gather (x : X) (n : Nat) (v : V) : M (List V) := match seqOf v with
  | some l => return l
  | none => if known v = true then raise x else do forNext (← call "iter" [v]) (fun x a => return a ++ [x]) n []
def Gathered (x : X) (n : Nat) (v : V) (w : World) (s : S) (y : R (List V)) : Prop := OnSome (seqOf v) (fun l => y = (.ok l, s)) ((known v = true → y = (.error x, s)) ∧
  (¬known v = true → On (w.ask "iter" [v] s) y fun it s => ForNext it (fun x a s z => z = (.ok (a ++ [x]), s)) w n [] s y))
theorem gathered_iff {x n v w s y} : Gathered x n v w s y ↔ y = gather x n v w s := by
  refine (optR_iff (p := fun l => (.ok l, s)) (q := (if known v = true then raise x else do forNext (← call "iter" [v]) (fun x a => return a ++ [x]) n [] : M (List V)) w s) (fun _ => Iff.rfl) (by
    rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => forNext_iff (body := fun x a => return a ++ [x]) (fun _ _ _ _ => Iff.rfl) _ _ _ _))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold gather; cases seqOf v <;> rfl
theorem gather_le {x n v} : Le (gather x n v) (gather x (n + 1) v) := by
  unfold gather; cases seqOf v with
  | some l => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => forNext_le n _)
/-- What map and starmap read from: the members that are left of a value that is known, or an iterator -/
inductive Src | left (l : List V) | from (it : V)
/-- `iter(v)` -/
def openS (v : V) : M Src := onSome (seqOf v) (fun l => return .left l) (if known v = true then raise (noIter v) else do let it ← call "iter" [v]; return .from it)
def OpenS (v : V) (w : World) (s : S) (y : R Src) : Prop := OnSome (seqOf v) (fun l => y = (.ok (.left l), s)) ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => y = (.ok (.from it), s)))
theorem openS_iff {v w s y} : OpenS v w s y ↔ y = openS v w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl))
/-- The next member of a source and what is left; none at the end, or after a StopIteration of next -/
def takeS : Src → M (Option (V × Src))
  | .left [] => return none
  | .left (x :: l) => return some (x, .left l)
  | .from it => tryX (do let x ← call "next" [it]; return some (x, .from it)) ["StopIteration"] fun _ => return none
def TakeS (w : World) (s : S) (y : R (Option (V × Src))) : Src → Prop
  | .left [] => y = (.ok none, s)
  | .left (x :: l) => y = (.ok (some (x, .left l)), s)
  | .from it => Tried (fun z : R (Option (V × Src)) => On (w.ask "next" [it] s) z fun x s => z = (.ok (some (x, .from it)), s)) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok v, s)
theorem takeS_iff {w s y} : ∀ {a}, TakeS w s y a ↔ y = takeS a w s
  | .left [] => Iff.rfl
  | .left (_ :: _) => Iff.rfl
  | .from it => by unfold TakeS takeS; dsimp only; rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### mapstar (:47-48) -/
def openAll : List V → List Src → M (List Src) | [], a => return a | v :: l, a => do let x ← openS v; openAll l (a ++ [x])
def OpenAll (w : World) (y : R (List Src)) : List V → List Src → S → Prop | [], a, s => y = (.ok a, s) | v :: l, a, s => Got (OpenS v w s) y fun x s => OpenAll w y l (a ++ [x]) s
theorem openAll_iff {w y} : ∀ l a s, OpenAll w y l a s ↔ y = openAll l a w s
  | [], _, _ => Iff.rfl
  | v :: l, a, s => by unfold OpenAll openAll; rw [bind_run]; exact got_iff (fun _ => openS_iff) fun _ _ => openAll_iff l _ _
/-- One member of each source, from the first on; at the end of one the later ones are not asked. -/
def takeAll : List Src → List V → List Src → M (Option (List V × List Src))
  | [], xs, a => return some (xs, a)
  | q :: l, xs, a => do let r ← takeS q; onSome r (fun p => takeAll l (xs ++ [p.1]) (a ++ [p.2])) (return none)
def TakeAll (w : World) (y : R (Option (List V × List Src))) : List Src → List V → List Src → S → Prop
  | [], xs, a, s => y = (.ok (some (xs, a)), s)
  | q :: l, xs, a, s => Got (fun z => TakeS w s z q) y fun r s => OnSome r (fun p => TakeAll w y l (xs ++ [p.1]) (a ++ [p.2]) s) (y = (.ok none, s))
theorem takeAll_iff {w y} : ∀ l xs a s, TakeAll w y l xs a s ↔ y = takeAll l xs a w s
  | [], _, _, _ => Iff.rfl
  | q :: l, xs, a, s => by unfold TakeAll takeAll; rw [bind_run]; exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => takeAll_iff l _ _ _) Iff.rfl
/-- `f(*xs)`; none is what a StopIteration of f makes of it, which ends the list as if there were no more members (Python/bltinmodule.c:1571-1607). -/
def callS (f : V) (xs : List V) : M (Option V) := tryX (do let r ← applyV f xs; return some r) ["StopIteration"] fun _ => return none
def CallS (f : V) (xs : List V) (w : World) (s : S) (y : R (Option V)) : Prop := Tried (fun z : R (Option V) => Got (ApplyAt f xs w s) z fun r s => z = (.ok (some r), s)) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok v, s)
theorem callS_iff {f xs w s y} : CallS f xs w s y ↔ y = callS f xs w s := by
  unfold callS; rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => apply_iff) fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
theorem callS_le {f xs} : Le (callS f xs) (callS f xs) := le_refl _
/-- The answers of f, in their order, until a source or a StopIteration ends it -/
def mapOver (f : V) : Nat → List Src → List V → M V
  | 0, _, _ => raise fuelX
  | n + 1, l, a => do let r ← takeAll l [] []; onSome r (fun p => do let v ← callS f p.1; onSome v (fun v => mapOver f n p.2 (a ++ [v])) (return V.list a)) (return V.list a)
def MapOver (f : V) (w : World) (y : R V) : Nat → List Src → List V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, l, a, s => Got (TakeAll w · l [] [] s) y fun r s => OnSome r (fun p => Got (CallS f p.1 w s) y fun v s => OnSome v (fun v => MapOver f w y n p.2 (a ++ [v]) s) (y = (.ok (V.list a), s))) (y = (.ok (V.list a), s))
theorem mapOver_iff {f w y} : ∀ n l a s, MapOver f w y n l a s ↔ y = mapOver f n l a w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, l, a, s => by
    unfold MapOver mapOver; rw [bind_run]
    exact got_iff (fun _ => takeAll_iff _ _ _ _) fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => callS_iff) fun _ _ => onSome_iff (fun _ => mapOver_iff n _ _ _) Iff.rfl) Iff.rfl
theorem mapOver_le {f} : ∀ n l a, Le (mapOver f n l a) (mapOver f (n + 1) l a)
  | 0, _, _ => le_none _
  | n + 1, _, _ => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_onSome (fun _ => mapOver_le n _ _) (le_refl _)) (le_refl _)
def fewX : X := typeX (cs "map() must have at least two arguments.")
/-- `list(map(*args))`: the first member of args is the function, each other one is asked for its iterator before the first call. -/
def mapStar (n : Nat) (args : V) : M V := do
  let l ← gather (noStar args) n args
  if l.length < 2 then raise fewX else do
    let q ← openAll (l.drop 1) []
    mapOver (l.headD .none) n q []
def MapStarAt (n : Nat) (args : V) (w : World) (s : S) (y : R V) : Prop := Got (Gathered (noStar args) n args w s) y fun l s => (l.length < 2 → y = (.error fewX, s)) ∧ (¬l.length < 2 →
  Got (OpenAll w · (l.drop 1) [] s) y fun q s => MapOver (l.headD .none) w y n q [] s)
theorem mapStar_iff {n args w s y} : MapStarAt n args w s y ↔ y = mapStar n args w s := by
  unfold MapStarAt mapStar; rw [bind_run]
  exact got_iff (fun _ => gathered_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => openAll_iff _ _ _) fun _ _ => mapOver_iff _ _ _ _)
theorem mapStar_settled (args : V) : Settled fun n => mapStar n args := settled fun _ => le_bind gather_le fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => mapOver_le _ _ _)

/-! ### starmapstar (:50-51) -/
/-- The answers of f for the members of a source, each taken apart as `tuple(x)` does; a StopIteration of that or of f ends the list (Modules/itertoolsmodule.c:1834-1855). -/
def starOver (f : V) (k : Nat) : Nat → Src → List V → M V
  | 0, _, _ => raise fuelX
  | n + 1, q, a => do
    let r ← takeS q
    onSome r (fun p => do
      let v ← tryX (do let l ← gather (noIter p.1) k p.1; let r ← applyV f l; return some r) ["StopIteration"] fun _ => return none
      onSome v (fun v => starOver f k n p.2 (a ++ [v])) (return V.list a)) (return V.list a)
def StarOver (f : V) (k : Nat) (w : World) (y : R V) : Nat → Src → List V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, q, a, s => Got (TakeS w s · q) y fun r s => OnSome r (fun p =>
      Got (fun z : R (Option V) => Tried (fun z' : R (Option V) => Got (Gathered (noIter p.1) k p.1 w s) z' fun l s => Got (ApplyAt f l w s) z' fun r s => z' = (.ok (some r), s)) ["StopIteration"] z (fun _ s => z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun v s =>
      OnSome v (fun v => StarOver f k w y n p.2 (a ++ [v]) s) (y = (.ok (V.list a), s))) (y = (.ok (V.list a), s))
theorem starOver_iff {f k w y} : ∀ n q a s, StarOver f k w y n q a s ↔ y = starOver f k n q a w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, q, a, s => by
    unfold StarOver starOver; rw [bind_run]
    exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => by
      rw [bind_run]
      exact got_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => gathered_iff) fun _ _ => got_iff (fun _ => apply_iff) fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
        fun _ _ => onSome_iff (fun _ => starOver_iff n _ _ _) Iff.rfl) Iff.rfl
theorem starOver_le {f} : ∀ n q a k, Le (starOver f k n q a) (starOver f (k + 1) (n + 1) q a)
  | 0, _, _, _ => le_none _
  | n + 1, _, _, k => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_try (by decide) (le_bind gather_le fun _ => le_refl _) fun _ => le_refl _) fun _ => le_onSome (fun _ => starOver_le n _ _ k) (le_refl _)) (le_refl _)
/-- `list(itertools.starmap(args[0], args[1]))` -/
def starMapStar (n : Nat) (args : V) : M V := do
  let f ← nthM args 0
  let v ← nthM args 1
  let q ← openS v
  starOver f n n q []
def StarMapStarAt (n : Nat) (args : V) (w : World) (s : S) (y : R V) : Prop := Got (NthAt args 0 w s) y fun f s => Got (NthAt args 1 w s) y fun v s => Got (OpenS v w s) y fun q s => StarOver f n w y n q [] s
theorem starMapStar_iff {n args w s y} : StarMapStarAt n args w s y ↔ y = starMapStar n args w s := by
  unfold StarMapStarAt starMapStar; simp only [bind_run]
  exact got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => openS_iff) fun _ _ => starOver_iff _ _ _ _
theorem starMapStar_settled (args : V) : Settled fun n => starMapStar n args := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => starOver_le _ _ _ _

/-! ### RemoteTraceback (:58-61), ExceptionWithTraceback (:64-70), rebuild_exc (:72-74) -/
/-- An object that the module makes: the name of its class and what it was made from -/
def madeV (c : String) (l : List V) : V := V.list (cls c :: l)
/-- `type(v)`: of an exception and of a value that is known by its name; of an object it is asked. -/
def typeOf (v : V) : M V := onSome (excOf v) (fun e => return .meth (e.mro.headD [])) (if known v = true then return .meth (kindOf v) else call "type" [v])
def TypeOf (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (excOf v) (fun e => y = (.ok (.meth (e.mro.headD [])), s)) ((known v = true → y = (.ok (.meth (kindOf v)), s)) ∧ (¬known v = true → y = w.ask "type" [v] s))
theorem typeOf_iff {v w s y} : TypeOf v w s y ↔ y = typeOf v w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `''.join(v)` -/
def joinE (v : V) : M V := do let t ← joinM' [] v; return .str t
def JoinE (v : V) (w : World) (s : S) (y : R V) : Prop := Got (JoinAt' [] v w s) y fun t s => y = (.ok (.str t), s)
theorem joinE_iff {v w s y} : JoinE v w s y ↔ y = joinE v w s := by unfold joinE; rw [bind_run]; exact got_iff (fun _ => joinM'_iff) fun _ _ => Iff.rfl
/-- `'\n"""\n%s"""' % t` for a text -/
def quoted (v : V) : M V := do let t ← strN v; return .str (cs "\n\"\"\"\n" ++ (t ++ cs "\"\"\""))
def Quoted (v : V) (w : World) (s : S) (y : R V) : Prop := StrN v w s y fun t s => y = (.ok (.str (cs "\n\"\"\"\n" ++ (t ++ cs "\"\"\""))), s)
theorem quoted_iff {v w s y} : Quoted v w s y ↔ y = quoted v w s := by unfold quoted; rw [bind_run]; exact strN_iff fun _ _ => Iff.rfl
/-- The argument is kept as it is; the answer is None. -/
def rtInit (tb : V) : M (V) := do
  let _ ← keep [("self.tb", tb)]
  return V.none
def RtInitAt (tb : V) (w : World) (s : S) (y : R (V)) : Prop := Got (fun z0 : R V => z0 = (.ok .none, told [("self.tb", tb)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem rtInit_iff {tb : V} {w s y} : RtInitAt tb w s y ↔ y = rtInit tb w s := by
  unfold RtInitAt rtInit; mp

/-- self.tb as it is, which `str()` takes when it is a text -/
def rtStr : M (V) := do
  let t ← ownA "self.tb" "RemoteTraceback"
  return t
def RtStrAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self.tb" "RemoteTraceback" y fun t =>
  y = (.ok t, s)
theorem rtStr_iff {w s y} : RtStrAt w s y ↔ y = rtStr w s := by
  unfold RtStrAt rtStr; mp

/-- The text of traceback.format_exception(type(exc), exc, tb) in one, in quotes, with the exception itself -/
def ewInit (exc : V) (tb : V) : M (V) := do
  let c ← typeOf exc
  let l ← call "traceback.format_exception" [c, exc, tb]
  let t ← joinE l
  let _ ← keep [("self.exc", exc)]
  let t ← quoted t
  let _ ← keep [("self.tb", t)]
  return V.none
def EwInitAt (exc : V) (tb : V) (w : World) (s : S) (y : R (V)) : Prop := Got (TypeOf exc w s) y fun c s =>
  On (w.ask "traceback.format_exception" [c, exc, tb] s) y fun l s =>
  Got (JoinE l w s) y fun t s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.exc", exc)] s)) y fun _ s =>
  Got (Quoted t w s) y fun t s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.tb", t)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem ewInit_iff {exc : V} {tb : V} {w s y} : EwInitAt exc tb w s y ↔ y = ewInit exc tb w s := by
  unfold EwInitAt ewInit; mp

/-- `rebuild_exc, (self.exc, self.tb)`: a new pair, where rebuild_exc is not called -/
def ewReduce : M (V) := do
  let e ← ownA "self.exc" "ExceptionWithTraceback"
  let t ← ownA "self.tb" "ExceptionWithTraceback"
  return (Dt.tupleV [cls "rebuild_exc", Dt.tupleV [e, t]])
def EwReduceAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self.exc" "ExceptionWithTraceback" y fun e =>
  Own s "self.tb" "ExceptionWithTraceback" y fun t =>
  y = (.ok (Dt.tupleV [cls "rebuild_exc", Dt.tupleV [e, t]]), s)
theorem ewReduce_iff {w s y} : EwReduceAt w s y ↔ y = ewReduce w s := by
  unfold EwReduceAt ewReduce; mp

/-- The cause of exc is a new RemoteTraceback(tb), and exc itself is the answer. -/
def rebuildExc (exc : V) (tb : V) : M (V) := do
  let _ ← setTo exc "__cause__" (madeV "RemoteTraceback" [tb])
  return exc
def RebuildExcAt (exc : V) (tb : V) (w : World) (s : S) (y : R (V)) : Prop := Got (SetTo exc "__cause__" (madeV "RemoteTraceback" [tb]) w s) y fun _ s =>
  y = (.ok exc, s)
theorem rebuildExc_iff {exc : V} {tb : V} {w s y} : RebuildExcAt exc tb w s y ↔ y = rebuildExc exc tb w s := by
  unfold RebuildExcAt rebuildExc; mp

/-! ### MaybeEncodingError (:84-94), _helper_reraises_exception (:142-144) -/
/-- The texts of repr(exc) and repr(value), which are also what the exception has as its args -/
def meInit (exc : V) (value : V) : M (V) := do
  let a ← reprV exc
  let _ ← keep [("self.exc", .str a)]
  let b ← reprV value
  let _ ← keep [("self.value", .str b)]
  let a ← ownA "self.exc" "MaybeEncodingError"
  let b ← ownA "self.value" "MaybeEncodingError"
  let _ ← keep [("self.args", Dt.tupleV [a, b])]
  return V.none
def MeInitAt (exc : V) (value : V) (w : World) (s : S) (y : R (V)) : Prop := ReprV w y exc s fun a s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.exc", .str a)] s)) y fun _ s =>
  ReprV w y value s fun b s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.value", .str b)] s)) y fun _ s =>
  Own s "self.exc" "MaybeEncodingError" y fun a =>
  Own s "self.value" "MaybeEncodingError" y fun b =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.args", Dt.tupleV [a, b])] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem meInit_iff {exc : V} {value : V} {w s y} : MeInitAt exc value w s y ↔ y = meInit exc value w s := by
  unfold MeInitAt meInit; mp

/-- The value comes first and the reason behind it; the value is a text before the reason is read, as CPython compiles this % with a tuple. -/
def meStr : M (V) := do
  let v ← ownA "self.value" "MaybeEncodingError"
  let v ← strN v
  let e ← ownA "self.exc" "MaybeEncodingError"
  let e ← strN e
  return (.str (cs "Error sending result: '" ++ (v ++ (cs "'. Reason: '" ++ (e ++ cs "'")))))
def MeStrAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self.value" "MaybeEncodingError" y fun v =>
  StrN v w s y fun v s =>
  Own s "self.exc" "MaybeEncodingError" y fun e =>
  StrN e w s y fun e s =>
  y = (.ok (.str (cs "Error sending result: '" ++ (v ++ (cs "'. Reason: '" ++ (e ++ cs "'"))))), s)
theorem meStr_iff {w s y} : MeStrAt w s y ↔ y = meStr w s := by
  unfold MeStrAt meStr; mp

/-- The name of the class of self, and str(self) -/
def meRepr : M (V) := do
  let c ← glob "self.__class__.__name__"
  let c ← strN c
  let t ← call "str" [cls "self"]
  let t ← strN t
  return (.str (cs "<" ++ (c ++ (cs ": " ++ (t ++ cs ">")))))
def MeReprAt (w : World) (s : S) (y : R (V)) : Prop := Glob s "self.__class__.__name__" y fun c =>
  StrN c w s y fun c s =>
  On (w.ask "str" [cls "self"] s) y fun t s =>
  StrN t w s y fun t s =>
  y = (.ok (.str (cs "<" ++ (c ++ (cs ": " ++ (t ++ cs ">"))))), s)
theorem meRepr_iff {w s y} : MeReprAt w s y ↔ y = meRepr w s := by
  unfold MeReprAt meRepr; mp

/-- `raise ex` -/
def reraise (ex : V) : M (V) := do
  raiseIt ex
def ReraiseAt (ex : V) (w : World) (s : S) (y : R (V)) : Prop := RaiseIt ex w s y
theorem reraise_iff {ex : V} {w s y} : ReraiseAt ex w s y ↔ y = reraise ex w s := by
  unfold ReraiseAt reraise; mp

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
