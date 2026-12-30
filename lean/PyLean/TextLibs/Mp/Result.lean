import PyLean.TextLibs.Bw.Read

/-! Lib/multiprocessing/pool.py: ApplyResult, MapResult, IMapIterator and IMapUnorderedIterator -/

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

/-! ### What the methods share -/
theorem ownEnd_iff {n c w s y} : (Own s n c y fun v => y = (.ok v, s)) ↔ y = ownA n c w s := by
  refine (own_iff (n := n) (c := c) (s := s) (w := w) (y := y) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  rcases ownA n c w s with ⟨_ | _, _⟩ <;> rfl
/-- One step of a proof as `bw1` -/
macro "mp1" : tactic => `(tactic| first | exact ownEnd_iff | exact apply_iff | exact stepped_iff | exact Wb.eqV_iff | refine withM_iff (fun _ _ => Iff.rfl) (fun _ _ _ => ?_) | bw1 | exact ownEnd_iff)
macro "mp" : tactic => `(tactic| repeat' mp1)
/-- `del c[k]` for the cache of a pool, an object with a `__delitem__` of its own -/
def dropFrom (c k : V) : M V := if known c = true then raise badShape else call "del[]" [c, k]
def DropFrom (c k : V) (w : World) (s : S) (y : R V) : Prop := (known c = true → y = (.error badShape, s)) ∧ (¬known c = true → y = w.ask "del[]" [c, k] s)
theorem dropFrom_iff {c k w s y} : DropFrom c k w s y ↔ y = dropFrom c k w s := by unfold dropFrom; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `c[k] = v` for it -/
def storeIn (c k v : V) : M V := if known c = true then raise badShape else call "[]=" [c, k, v]
def StoreIn (c k v : V) (w : World) (s : S) (y : R V) : Prop := (known c = true → y = (.error badShape, s)) ∧ (¬known c = true → y = w.ask "[]=" [c, k, v] s)
theorem storeIn_iff {c k v w s y} : StoreIn c k v w s y ↔ y = storeIn c k v w s := by unfold storeIn; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `v += 1` or `v -= 1` for a number that only the class itself sets -/
def stepped (v : V) (op : String) (d : Int) : M V := onSome (numOf v) (fun i => return .int (i + d)) (if known v = true then raise badShape else call op [v, .int 1])
def Stepped (v : V) (op : String) (d : Int) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf v) (fun i => y = (.ok (.int (i + d)), s)) ((known v = true → y = (.error badShape, s)) ∧ (¬known v = true → y = w.ask op [v, .int 1] s))
theorem stepped_iff {v op d w s y} : Stepped v op d w s y ↔ y = stepped v op d w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- An exception as a value: a mark of its own, its text and the names of its classes. No list, tuple or other value of a program is written so. -/
def excV (e : X) : V := V.cons (.meth (cs "exception")) (.cons (.str e.text) (V.list (e.mro.map .str)))
def namesOf : V → Option (List T) | .nil => some [] | .cons (.str t) r => (namesOf r).map (t :: ·) | _ => none
def excOf : V → Option X | .cons (.meth n) (.cons (.str t) m) => if n = cs "exception" then (match namesOf m with | some (c :: l) => some ⟨c :: l, t⟩ | _ => none) else none | _ => none
def noExc : X := typeX (cs "exceptions must derive from BaseException")
/-- `raise v` -/
def raiseIt (v : V) : M V := match excOf v with | some e => raise e | none => raise noExc
def RaiseIt (v : V) (_ : World) (s : S) (y : R V) : Prop := (∀ e : X, e.mro ≠ [] → v = excV e → y = (.error e, s)) ∧ ((∀ e : X, e.mro ≠ [] → v ≠ excV e) → y = (.error noExc, s))
theorem names_list : ∀ l : List T, namesOf (V.list (l.map .str)) = some l
  | [] => rfl
  | t :: l => by show (namesOf (V.list (l.map .str))).map (t :: ·) = _; rw [names_list l]; rfl
theorem names_only : ∀ v l, namesOf v = some l → v = V.list (l.map .str)
  | .nil, _, h => by cases h; rfl
  | .cons (.str t) r, l, h => by
    unfold namesOf at h
    cases e : namesOf r with
    | none => rw [e] at h; cases h
    | some q => rw [e] at h; cases h; rw [names_only r q e]; rfl
theorem excOf_obj (e : X) (h : e.mro ≠ []) : excOf (excV e) = some e := by
  show (if cs "exception" = cs "exception" then (match namesOf (V.list (e.mro.map .str)) with | some (c :: l) => some (⟨c :: l, e.text⟩ : X) | _ => none) else none) = _
  rw [if_pos rfl, names_list]
  rcases e with ⟨_ | ⟨c, l⟩, t⟩
  · exact absurd rfl h
  · rfl
theorem excOf_only {v e} (h : excOf v = some e) : e.mro ≠ [] ∧ v = excV e := by
  unfold excOf at h
  split at h
  · rename_i n t m
    split at h
    · rename_i k
      split at h
      · rename_i c l q; cases h; exact ⟨by simp, by rw [names_only m _ q, k]; rfl⟩
      · cases h
    · cases h
  · cases h
theorem raiseIt_iff {v w s y} : RaiseIt v w s y ↔ y = raiseIt v w s := by
  unfold raiseIt
  cases h : excOf v with
  | some e =>
    obtain ⟨n, rfl⟩ := excOf_only h
    exact ⟨fun q => q.1 e n rfl, fun q => ⟨fun f m r => by have := excOf_obj f m; rw [← r, h] at this; cases this; exact q, fun k => absurd rfl (k e n)⟩⟩
  | none =>
    have k : ∀ e : X, e.mro ≠ [] → v ≠ excV e := fun e m r => by rw [r, excOf_obj e m] at h; cases h
    exact ⟨fun q => q.2 k, fun q => ⟨fun e m r => absurd r (k e m), fun _ => q⟩⟩
/-- `self.n` of an ApplyResult or a MapResult, and of an IMapIterator -/
abbrev res (n : String) : M V := ownA n "ApplyResult"
/-! ### ApplyResult.__init__ (:747-754), ready (:756-757), successful (:759-762), wait (:764-765), get (:767-774) -/
/-- The result has a new Event and the next number of job_counter, and is put into the cache of the pool under this number. -/
def arInit (pool cb eb : V) : M V := do
  let _ ← keep [("self._pool", pool)]
  let e ← call "threading.Event" []
  let _ ← keep [("self._event", e)]
  let j ← glob "job_counter"
  let n ← call "next" [j]
  let _ ← keep [("self._job", n)]
  let c ← method "._cache" pool []
  let _ ← keep [("self._cache", c), ("self._callback", cb), ("self._error_callback", eb)]
  let c ← ownA "self._cache" "ApplyResult"
  let j ← ownA "self._job" "ApplyResult"
  let _ ← storeIn c j (cls "self")
  return .none
def ArInitAt (pool cb eb : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z : R V => z = (.ok .none, told [("self._pool", pool)] s)) y fun _ s =>
  On (w.ask "threading.Event" [] s) y fun e s =>
  Got (fun z : R V => z = (.ok .none, told [("self._event", e)] s)) y fun _ s =>
  Glob s "job_counter" y fun j =>
  On (w.ask "next" [j] s) y fun n s =>
  Got (fun z : R V => z = (.ok .none, told [("self._job", n)] s)) y fun _ s =>
  Got (Method "._cache" pool [] [] w s) y fun c s =>
  Got (fun z : R V => z = (.ok .none, told [("self._cache", c), ("self._callback", cb), ("self._error_callback", eb)] s)) y fun _ s =>
  Own s "self._cache" "ApplyResult" y fun c =>
  Own s "self._job" "ApplyResult" y fun j =>
  Got (StoreIn c j (cls "self") w s) y fun _ s =>
  y = (.ok .none, s)
theorem arInit_iff {pool cb eb : V} {w s y} : ArInitAt pool cb eb w s y ↔ y = arInit pool cb eb w s := by
  unfold ArInitAt arInit
  mp

/-- What is_set() of the event gives -/
def arReady : M V := do
  let e ← ownA "self._event" "ApplyResult"
  method "is_set" e []
def ArReadyAt  (w : World) (s : S) (y : R V) : Prop := Own s "self._event" "ApplyResult" y fun e =>
  Method "is_set" e [] [] w s y
theorem arReady_iff  {w s y} : ArReadyAt  w s y ↔ y = arReady  w s := by
  unfold ArReadyAt arReady
  mp

/-- The first of the pair that _set was given, and a ValueError before that -/
def arSuccessful : M V := do
  let b ← call "self.ready" []
  ifV b (do let v ← ownA "self._success" "ApplyResult"; return v) (do let r ← call "repr" [cls "self"]; let r ← strN r; raise (builtinX "ValueError" [] (r ++ cs " not ready")))
def ArSuccessfulAt  (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.ready" [] s) y fun b s =>
  IfV b w s y (fun s => Own s "self._success" "ApplyResult" y fun v =>
  y = (.ok v, s)) fun s => On (w.ask "repr" [cls "self"] s) y fun r s =>
  StrN r w s y fun r s =>
  y = (.error (builtinX "ValueError" [] (r ++ cs " not ready")), s)
theorem arSuccessful_iff  {w s y} : ArSuccessfulAt  w s y ↔ y = arSuccessful  w s := by
  unfold ArSuccessfulAt arSuccessful
  mp

/-- The event is waited for; what its wait gives is lost. -/
def arWait (timeout0 : O) : M V := do
  let t := dflt timeout0 .none
  let e ← ownA "self._event" "ApplyResult"
  let _ ← method "wait" e [t]
  return .none
def ArWaitAt (timeout0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg timeout0 .none t → Own s "self._event" "ApplyResult" y fun e =>
  Got (Method "wait" e [t] [] w s) y fun _ s =>
  y = (.ok .none, s)
theorem arWait_iff {timeout0 : O} {w s y} : ArWaitAt timeout0 w s y ↔ y = arWait timeout0 w s := by
  unfold ArWaitAt arWait; simp only [arg_all]
  mp

/-- The value, or its exception; a TimeoutError of multiprocessing when it is not ready -/
def arGet (timeout0 : O) : M V := do
  let t := dflt timeout0 .none
  let _ ← call "self.wait" [t]
  let b ← call "self.ready" []
  ifV b (do let v ← ownA "self._success" "ApplyResult"; ifV v (do let r ← ownA "self._value" "ApplyResult"; return r) (do let r ← ownA "self._value" "ApplyResult"; raiseIt r)) (raise (builtinX "TimeoutError" ["ProcessError"]))
def ArGetAt (timeout0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg timeout0 .none t → On (w.ask "self.wait" [t] s) y fun _ s =>
  On (w.ask "self.ready" [] s) y fun b s =>
  IfV b w s y (fun s => Own s "self._success" "ApplyResult" y fun v =>
  IfV v w s y (fun s => Own s "self._value" "ApplyResult" y fun r =>
  y = (.ok r, s)) fun s => Own s "self._value" "ApplyResult" y fun r =>
  RaiseIt r w s y) fun s => y = (.error (builtinX "TimeoutError" ["ProcessError"]), s)
theorem arGet_iff {timeout0 : O} {w s y} : ArGetAt timeout0 w s y ↔ y = arGet timeout0 w s := by
  unfold ArGetAt arGet; simp only [arg_all]
  mp

/-! ### ApplyResult._set (:776-784) -/
/-- The event is set (before or after), the job leaves the cache and the pool is let go. -/
def endJob (setFirst : Bool) : M V := do
  let _ ← (if setFirst = true then (do let e ← ownA "self._event" "ApplyResult"; method "set" e []) else return .none)
  let c ← ownA "self._cache" "ApplyResult"
  let j ← ownA "self._job" "ApplyResult"
  let _ ← dropFrom c j
  let _ ← (if setFirst = true then return .none else (do let e ← ownA "self._event" "ApplyResult"; method "set" e []))
  let _ ← keep [("self._pool", .none)]
  return .none
def EndJob  (setFirst : Bool) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (setFirst = true → Own s "self._event" "ApplyResult" z fun e =>
  Method "set" e [] [] w s z) ∧ (¬(setFirst = true) → z = (.ok .none, s))) y fun _ s =>
  Own s "self._cache" "ApplyResult" y fun c =>
  Own s "self._job" "ApplyResult" y fun j =>
  Got (DropFrom c j w s) y fun _ s =>
  Got (fun z => (setFirst = true → z = (.ok .none, s)) ∧ (¬(setFirst = true) → Own s "self._event" "ApplyResult" z fun e =>
  Method "set" e [] [] w s z)) y fun _ s =>
  Got (fun z : R V => z = (.ok .none, told [("self._pool", .none)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem endJob_iff {setFirst : Bool} {w s y} : EndJob  setFirst w s y ↔ y = endJob setFirst w s := by
  unfold EndJob  endJob
  mp

/-- `self.n(self._value)` -/
def tellIf (n : String) : M V := do
  let f ← ownA n "ApplyResult"
  let v ← ownA "self._value" "ApplyResult"
  applyV f [v]
def TellIf  (n : String) (w : World) (s : S) (y : R V) : Prop := Own s n "ApplyResult" y fun f =>
  Own s "self._value" "ApplyResult" y fun v =>
  ApplyAt f [v] w s y
theorem tellIf_iff {n : String} {w s y} : TellIf  n w s y ↔ y = tellIf n w s := by
  unfold TellIf  tellIf
  mp

/-- The pair is kept, the callback for a success or the one for an error gets the value, then the event is set and the job leaves the cache. -/
def arSet (i obj : V) : M V := do
  let q ← unpack2 obj
  let a := q.1
  let b := q.2
  let _ ← keep [("self._success", a), ("self._value", b)]
  let f ← ownA "self._callback" "ApplyResult"
  let _ ← ifV f (do let v ← ownA "self._success" "ApplyResult"; ifV v (tellIf "self._callback") (return .none)) (return .none)
  let f ← ownA "self._error_callback" "ApplyResult"
  let _ ← ifV f (do let v ← ownA "self._success" "ApplyResult"; ifV v (return .none) (tellIf "self._error_callback")) (return .none)
  endJob true
def ArSetAt (i obj : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 obj w s y fun a b s =>
  Got (fun z : R V => z = (.ok .none, told [("self._success", a), ("self._value", b)] s)) y fun _ s =>
  Own s "self._callback" "ApplyResult" y fun f =>
  Got (fun z => IfV f w s z (fun s => Own s "self._success" "ApplyResult" z fun v =>
  IfV v w s z (fun s => TellIf "self._callback" w s z) fun s => z = (.ok .none, s)) fun s => z = (.ok .none, s)) y fun _ s =>
  Own s "self._error_callback" "ApplyResult" y fun f =>
  Got (fun z => IfV f w s z (fun s => Own s "self._success" "ApplyResult" z fun v =>
  IfV v w s z (fun s => z = (.ok .none, s)) fun s => TellIf "self._error_callback" w s z) fun s => z = (.ok .none, s)) y fun _ s =>
  EndJob true w s y
theorem arSet_iff {i obj : V} {w s y} : ArSetAt i obj w s y ↔ y = arSet i obj w s := by
  unfold ArSetAt arSet
  mp

/-! ### MapResult.__init__ (:796-807), MapResult._set (:809-831) -/
/-- `[None] * n` for a number that a list may have -/
def nones (v : V) : M V := onSome (numOf v) (fun i => if i ≤ 2 ^ 40 then return V.list (List.replicate i.toNat .none) else raise badShape) (if known v = true then raise (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindOf v ++ cs "'"))) else raise badShape)
def Nones (v : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (numOf v) (fun i => (i ≤ 2 ^ 40 → ∀ l : List V, (l.length = i.toNat ∧ ∀ x ∈ l, x = .none) → y = (.ok (V.list l), s)) ∧ (¬i ≤ 2 ^ 40 → y = (.error badShape, s)))
  ((known v = true → y = (.error (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem nones_iff {v w s y} : Nones v w s y ↔ y = nones v w s := onSome_iff (fun i => by rw [ite_run]; exact if_iff ⟨fun h => h _ ⟨List.length_replicate, fun _ m => List.eq_of_mem_replicate m⟩, fun h t q => by rw [List.eq_replicate_iff.2 q]; exact h⟩ Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `length//chunksize + bool(length % chunksize)`, the number of the pieces -/
def pieces (l c : V) : M V := onSome (numOf l) (fun l => onSome (numOf c) (fun c => if 0 < c then return .int ((l + c - 1) / c) else raise badShape) (raise badShape)) (raise badShape)
def Pieces (l c : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (numOf l) (fun l => OnSome (numOf c) (fun c => (0 < c → ∀ q : Int, (q - 1) * c < l ∧ l ≤ q * c → y = (.ok (.int q), s)) ∧ (¬0 < c → y = (.error badShape, s))) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem piece_iff {l c q : Int} (h : 0 < c) : ((q - 1) * c < l ∧ l ≤ q * c) ↔ q = (l + c - 1) / c := by
  have e : (q - 1) * c = q * c - c := by rw [Int.sub_mul, Int.one_mul]
  rw [e]
  constructor
  · intro ⟨a, b⟩
    refine Int.le_antisymm ((Int.le_ediv_iff_mul_le h).2 (by omega)) (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul h).2 ?_))
    rw [Int.add_mul, Int.one_mul]; omega
  · intro r
    have a := (Int.le_ediv_iff_mul_le h).1 (Int.le_of_eq r)
    have b := (Int.ediv_lt_iff_lt_mul h).1 (Int.lt_add_one_iff.2 (Int.le_of_eq r.symm))
    rw [Int.add_mul, Int.one_mul] at b; omega
theorem pieces_iff {l c w s y} : Pieces l c w s y ↔ y = pieces l c w s := onSome_iff (fun l => onSome_iff (fun c => by
  rw [ite_run]
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases h : 0 < c
  · rw [if_pos h]; exact k.1 h _ ((piece_iff h).2 rfl)
  · rw [if_neg h]; exact k.2 h
  · rw [if_pos h] at k; exact ⟨fun _ q r => by rw [(piece_iff h).1 r]; exact k, fun n => absurd h n⟩
  · rw [if_neg h] at k; exact ⟨fun p => absurd p h, fun _ => k⟩) Iff.rfl) Iff.rfl
/-- The value is a list of None of the given length; what is left is the number of the pieces, and with a chunksize of 0 or less the result is ready at once. -/
def mrInit (pool chunk length cb eb : V) : M V := do
  let _ ← call "ApplyResult.__init__" [cls "self", pool, cb] [(cs "error_callback", eb)]
  let _ ← keep [("self._success", .bool true)]
  let l ← nones length
  let _ ← keep [("self._value", l), ("self._chunksize", chunk)]
  let b ← cmpM .le chunk (.int 0)
  ifV b (do let _ ← keep [("self._number_left", .int 0)]; let e ← ownA "self._event" "ApplyResult"; let _ ← method "set" e []; let c ← ownA "self._cache" "ApplyResult"; let j ← ownA "self._job" "ApplyResult"; let _ ← dropFrom c j; return .none) (do let q ← pieces length chunk; let _ ← keep [("self._number_left", q)]; return .none)
def MrInitAt (pool chunk length cb eb : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ApplyResult.__init__" [cls "self", pool, cb] s [(cs "error_callback", eb)]) y fun _ s =>
  Got (fun z : R V => z = (.ok .none, told [("self._success", .bool true)] s)) y fun _ s =>
  Got (Nones length w s) y fun l s =>
  Got (fun z : R V => z = (.ok .none, told [("self._value", l), ("self._chunksize", chunk)] s)) y fun _ s =>
  Got (CmpAt .le chunk (.int 0) w s) y fun b s =>
  IfV b w s y (fun s => Got (fun z : R V => z = (.ok .none, told [("self._number_left", .int 0)] s)) y fun _ s =>
  Own s "self._event" "ApplyResult" y fun e =>
  Got (Method "set" e [] [] w s) y fun _ s =>
  Own s "self._cache" "ApplyResult" y fun c =>
  Own s "self._job" "ApplyResult" y fun j =>
  Got (DropFrom c j w s) y fun _ s =>
  y = (.ok .none, s)) fun s => Got (Pieces length chunk w s) y fun q s =>
  Got (fun z : R V => z = (.ok .none, told [("self._number_left", q)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem mrInit_iff {pool chunk length cb eb : V} {w s y} : MrInitAt pool chunk length cb eb w s y ↔ y = mrInit pool chunk length cb eb w s := by
  unfold MrInitAt mrInit
  mp

/-- `l[a:b] = r` -/
def spliced (l r : List V) (a b : Int) : List V := let i := place l.length a; let j := max i (place l.length b); l.take i ++ (r ++ l.drop j)
where place (n : Nat) (a : Int) : Nat := if a < 0 then (a + n).toNat else min a.toNat n
def noAssign : X := typeX (cs "must assign iterable to extended slice")
/-- `self._value[i*self._chunksize:(i+1)*self._chunksize] = result` -/
def fillIn (l c i r : V) : M V := onSome (listOf l) (fun l => onSome (numOf c) (fun c => onSome (numOf i) (fun i => if (excOf r).isSome = true then raise noAssign else onSome (seqOf r) (fun r => (do let _ ← keep [("self._value", V.list (spliced l r (i * c) ((i + 1) * c)))]; return .none)) (if known r = true then raise noAssign else raise badShape)) (raise badShape)) (raise badShape)) (raise badShape)
def FillIn (l c i r : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (listOf l) (fun l => OnSome (numOf c) (fun c => OnSome (numOf i) (fun i => ((excOf r).isSome = true → y = (.error noAssign, s)) ∧ (¬(excOf r).isSome = true → OnSome (seqOf r) (fun r => y = (.ok .none, told [("self._value", V.list (spliced l r (i * c) ((i + 1) * c)))] s)) ((known r = true → y = (.error noAssign, s)) ∧ (¬known r = true → y = (.error badShape, s))))) (y = (.error badShape, s))) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem fillIn_iff {l c i r w s y} : FillIn l c i r w s y ↔ y = fillIn l c i r w s := onSome_iff (fun _ => onSome_iff (fun _ => onSome_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))) Iff.rfl) Iff.rfl) Iff.rfl
/-- Behind the last piece the callback n gets the value, and the job ends. -/
def mrDone (n : String) : M V := do
  let k ← ownA "self._number_left" "ApplyResult"
  let b ← Wb.eqV k (.int 0)
  ifV b (do let f ← ownA n "ApplyResult"; let _ ← ifV f (tellIf n) (return .none); endJob false) (return .none)
def MrDone  (n : String) (w : World) (s : S) (y : R V) : Prop := Own s "self._number_left" "ApplyResult" y fun k =>
  Got (Wb.EqV k (.int 0) w s) y fun b s =>
  IfV b w s y (fun s => Own s n "ApplyResult" y fun f =>
  Got (fun z => IfV f w s z (fun s => TellIf n w s z) fun s => z = (.ok .none, s)) y fun _ s =>
  EndJob false w s y) fun s => y = (.ok .none, s)
theorem mrDone_iff {n : String} {w s y} : MrDone  n w s y ↔ y = mrDone n w s := by
  unfold MrDone  mrDone
  mp

/-- A piece of the list, or the first exception; behind the last piece the callback for this case gets the value, and the job ends. -/
def mrSet (i pair : V) : M V := do
  let k ← ownA "self._number_left" "ApplyResult"
  let k ← stepped k "-" (-1)
  let _ ← keep [("self._number_left", k)]
  let q ← unpack2 pair
  let ok := q.1
  let r := q.2
  let both ← ifV ok (do let v ← ownA "self._success" "ApplyResult"; ifV v (return V.bool true) (return V.bool false)) (return V.bool false)
  if both = .bool true then (do let l ← ownA "self._value" "ApplyResult"; let c ← ownA "self._chunksize" "ApplyResult"; let _ ← fillIn l c i r; mrDone "self._callback") else (do let _ ← ifV ok (return V.none) (do let v ← ownA "self._success" "ApplyResult"; ifV v (do let _ ← keep [("self._success", .bool false), ("self._value", r)]; return V.none) (return V.none)); mrDone "self._error_callback")
def MrSetAt (i pair : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._number_left" "ApplyResult" y fun k =>
  Got (Stepped k "-" (-1) w s) y fun k s =>
  Got (fun z : R V => z = (.ok .none, told [("self._number_left", k)] s)) y fun _ s =>
  Unpack2 pair w s y fun ok r s =>
  Got (fun z => IfV ok w s z (fun s => Own s "self._success" "ApplyResult" z fun v =>
  IfV v w s z (fun s => z = (.ok (V.bool true), s)) fun s => z = (.ok (V.bool false), s)) fun s => z = (.ok (V.bool false), s)) y fun both s =>
  (both = .bool true → Own s "self._value" "ApplyResult" y fun l =>
  Own s "self._chunksize" "ApplyResult" y fun c =>
  Got (FillIn l c i r w s) y fun _ s =>
  MrDone "self._callback" w s y) ∧ (¬(both = .bool true) → Got (fun z => IfV ok w s z (fun s => z = (.ok V.none, s)) fun s => Own s "self._success" "ApplyResult" z fun v =>
  IfV v w s z (fun s => Got (fun z' : R V => z' = (.ok .none, told [("self._success", .bool false), ("self._value", r)] s)) z fun _ s =>
  z = (.ok V.none, s)) fun s => z = (.ok V.none, s)) y fun _ s =>
  MrDone "self._error_callback" w s y)
theorem mrSet_iff {i pair : V} {w s y} : MrSetAt i pair w s y ↔ y = mrSet i pair w s := by
  unfold MrSetAt mrSet
  mp

/-! ### IMapIterator.__init__ (:839-848), __iter__ (:850-851), next (:853-873), _set (:877-892), _set_length (:894-900), IMapUnorderedIterator._set (:908-915) -/
/-- A new Condition with a new Lock, the next number, a new deque and a new dict; no length yet -/
def imInit (pool : V) : M V := do
  let _ ← keep [("self._pool", pool)]
  let l ← call "threading.Lock" []
  let c ← call "threading.Condition" [l]
  let _ ← keep [("self._cond", c)]
  let j ← glob "job_counter"
  let n ← call "next" [j]
  let _ ← keep [("self._job", n)]
  let c ← method "._cache" pool []
  let _ ← keep [("self._cache", c)]
  let q ← call "collections.deque" []
  let _ ← keep [("self._items", q), ("self._index", .int 0), ("self._length", .none)]
  let d ← Sc.newDict []
  let _ ← keep [("self._unsorted", d)]
  let c ← ownA "self._cache" "IMapIterator"
  let j ← ownA "self._job" "IMapIterator"
  let _ ← storeIn c j (cls "self")
  return .none
def ImInitAt (pool : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z : R V => z = (.ok .none, told [("self._pool", pool)] s)) y fun _ s =>
  On (w.ask "threading.Lock" [] s) y fun l s =>
  On (w.ask "threading.Condition" [l] s) y fun c s =>
  Got (fun z : R V => z = (.ok .none, told [("self._cond", c)] s)) y fun _ s =>
  Glob s "job_counter" y fun j =>
  On (w.ask "next" [j] s) y fun n s =>
  Got (fun z : R V => z = (.ok .none, told [("self._job", n)] s)) y fun _ s =>
  Got (Method "._cache" pool [] [] w s) y fun c s =>
  Got (fun z : R V => z = (.ok .none, told [("self._cache", c)] s)) y fun _ s =>
  On (w.ask "collections.deque" [] s) y fun q s =>
  Got (fun z : R V => z = (.ok .none, told [("self._items", q), ("self._index", .int 0), ("self._length", .none)] s)) y fun _ s =>
  Got (Sc.NewDict [] w s) y fun d s =>
  Got (fun z : R V => z = (.ok .none, told [("self._unsorted", d)] s)) y fun _ s =>
  Own s "self._cache" "IMapIterator" y fun c =>
  Own s "self._job" "IMapIterator" y fun j =>
  Got (StoreIn c j (cls "self") w s) y fun _ s =>
  y = (.ok .none, s)
theorem imInit_iff {pool : V} {w s y} : ImInitAt pool w s y ↔ y = imInit pool w s := by
  unfold ImInitAt imInit
  mp

/-- `__iter__`: self, and nothing changes -/
def imIter : M V := return cls "self"
def ImIterAt (_ : World) (s : S) (y : R V) : Prop := y = (.ok (cls "self"), s)
theorem imIter_iff {w s y} : ImIterAt w s y ↔ y = imIter w s := Iff.rfl
def noItem : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'item' where it is not associated with a value")
/-- `self._index == self._length` -/
def full : M V := do
  let a ← ownA "self._index" "IMapIterator"
  let b ← ownA "self._length" "IMapIterator"
  Wb.eqV a b
def Full   (w : World) (s : S) (y : R V) : Prop := Own s "self._index" "IMapIterator" y fun a =>
  Own s "self._length" "IMapIterator" y fun b =>
  Wb.EqV a b w s y
theorem full_iff  {w s y} : Full   w s y ↔ y = full  w s := by
  unfold Full  full
  mp

/-- `self._items.popleft()`; when there is none, a StopIteration at the end, and else a TimeoutError, or the mark that the first time is over -/
def popItem (last : Bool) : M V := do
  tryX (do let q ← ownA "self._items" "IMapIterator"; method "popleft" q []) ["IndexError"] (fun _ => (do let b ← full; ifV b (do let _ ← keep [("self._pool", V.none)]; raise (builtinX "StopIteration" [])) (if last = true then raise (builtinX "TimeoutError" ["ProcessError"]) else return .meth [0])))
def PopItem  (last : Bool) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => Own s "self._items" "IMapIterator" x fun q =>
  Method "popleft" q [] [] w s x) ["IndexError"] y (fun _ s => Got (Full w s) y fun b s =>
  IfV b w s y (fun s => Got (fun z : R V => z = (.ok .none, told [("self._pool", V.none)] s)) y fun _ s =>
  y = (.error (builtinX "StopIteration" []), s)) fun s => (last = true → y = (.error (builtinX "TimeoutError" ["ProcessError"]), s)) ∧ (¬(last = true) → y = (.ok (.meth [0]), s))) fun v s => y = (.ok v, s)
theorem popItem_iff {last : Bool} {w s y} : PopItem  last w s y ↔ y = popItem last w s := by
  unfold PopItem  popItem
  mp

/-- The next item, for which it waits once -/
def imNext (timeout0 : O) : M V := do
  let t := dflt timeout0 .none
  let c ← ownA "self._cond" "IMapIterator"
  let it ← withM (raise noItem) c (fun _ => (do let it ← popItem false; if it = .meth [0] then (do let c ← ownA "self._cond" "IMapIterator"; let _ ← method "wait" c [t]; popItem true) else return it))
  let q ← unpack2 it
  let ok := q.1
  let v := q.2
  ifV ok (return v) (raiseIt v)
def ImNextAt (timeout0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg timeout0 .none t → Own s "self._cond" "IMapIterator" y fun c =>
  Got (fun z => WithM (fun s x' => x' = (.error noItem, s)) c (fun _ s x' => Got (PopItem false w s) x' fun it s =>
  (it = .meth [0] → Own s "self._cond" "IMapIterator" x' fun c =>
  Got (Method "wait" c [t] [] w s) x' fun _ s =>
  PopItem true w s x') ∧ (¬(it = .meth [0]) → x' = (.ok it, s))) w s z) y fun it s =>
  Unpack2 it w s y fun ok v s =>
  IfV ok w s y (fun s => y = (.ok v, s)) fun s => RaiseIt v w s y
theorem imNext_iff {timeout0 : O} {w s y} : ImNextAt timeout0 w s y ↔ y = imNext timeout0 w s := by
  unfold ImNextAt imNext; simp only [arg_all]
  mp

/-- `d.pop(k)` for a dict and a key that is there -/
def popD (d k : V) : M V := do let v ← Sc.itemAt d k; let _ ← Sc.onPairs d (fun l w s => writeTo d (dictV (l.filter fun p => !(sameKey s k p.1))) w s) (raise badShape); return v
def PopD (d k : V) (w : World) (s : S) (y : R V) : Prop := Got (Sc.ItemAt d k w s) y fun v s => Got (fun z => Sc.OnPairs d s (fun l => WriteTo d (dictV (l.filter fun p => !(sameKey s k p.1))) s z) (z = (.error badShape, s))) y fun _ s => y = (.ok v, s)
theorem popD_iff {d k w s y} : PopD d k w s y ↔ y = popD d k w s := by
  unfold popD; simp only [bind_run]
  exact got_iff (fun _ => Sc.itemAt_iff) fun _ _ => got_iff (fun _ => Sc.onPairs_iff (fun _ => writeTo_iff) Iff.rfl) fun _ _ => Iff.rfl
/-- The item is put behind the others, and index is one more. -/
def addItem (obj : V) : M V := do
  let q ← ownA "self._items" "IMapIterator"
  let _ ← method "append" q [obj]
  let i ← ownA "self._index" "IMapIterator"
  let i ← stepped i "+" 1
  let _ ← keep [("self._index", i)]
  return .none
def AddItem  (obj : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._items" "IMapIterator" y fun q =>
  Got (Method "append" q [obj] [] w s) y fun _ s =>
  Own s "self._index" "IMapIterator" y fun i =>
  Got (Stepped i "+" 1 w s) y fun i s =>
  Got (fun z : R V => z = (.ok .none, told [("self._index", i)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem addItem_iff {obj : V} {w s y} : AddItem  obj w s y ↔ y = addItem obj w s := by
  unfold AddItem  addItem
  mp

/-- One turn of `while self._index in self._unsorted` -/
def nextOf : M V := do
  let i ← ownA "self._index" "IMapIterator"
  let d ← ownA "self._unsorted" "IMapIterator"
  let b ← Sc.hasIn i d
  ifV b (do let d ← ownA "self._unsorted" "IMapIterator"; let i ← ownA "self._index" "IMapIterator"; let x ← popD d i; let _ ← addItem x; return .bool true) (return .bool false)
def NextOf   (w : World) (s : S) (y : R V) : Prop := Own s "self._index" "IMapIterator" y fun i =>
  Own s "self._unsorted" "IMapIterator" y fun d =>
  Got (Sc.HasIn i d w s) y fun b s =>
  IfV b w s y (fun s => Own s "self._unsorted" "IMapIterator" y fun d =>
  Own s "self._index" "IMapIterator" y fun i =>
  Got (PopD d i w s) y fun x s =>
  Got (AddItem x w s) y fun _ s =>
  y = (.ok (.bool true), s)) fun s => y = (.ok (.bool false), s)
theorem nextOf_iff  {w s y} : NextOf   w s y ↔ y = nextOf  w s := by
  unfold NextOf  nextOf
  mp

/-- `while self._index in self._unsorted` -/
def drain : Nat → M V | 0 => raise fuelX | n + 1 => do let b ← nextOf; if b = .bool true then drain n else return .none
def Drain (w : World) (y : R V) : Nat → S → Prop | 0, s => y = (.error fuelX, s) | n + 1, s => Got (NextOf w s) y fun b s => (b = .bool true → Drain w y n s) ∧ (¬b = .bool true → y = (.ok .none, s))
theorem drain_iff {w y} : ∀ n s, Drain w y n s ↔ y = drain n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by unfold Drain drain; rw [bind_run]; refine got_iff (fun _ => nextOf_iff) fun _ _ => ?_; rw [ite_run]; exact if_iff (drain_iff n _) Iff.rfl
theorem drain_le : ∀ n, Le (drain n) (drain (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (drain_le n) (le_refl _)
def drained (n : Nat) : M V := drain n
def Drained (n : Nat) (w : World) (s : S) (y : R V) : Prop := Drain w y n s
theorem drained_iff {n w s y} : Drained n w s y ↔ y = drained n w s := drain_iff n s
/-- The job leaves the cache, and the pool is let go. -/
def imEnd : M V := do
  let c ← ownA "self._cache" "IMapIterator"
  let j ← ownA "self._job" "IMapIterator"
  let _ ← dropFrom c j
  let _ ← keep [("self._pool", .none)]
  return .none
def ImEnd   (w : World) (s : S) (y : R V) : Prop := Own s "self._cache" "IMapIterator" y fun c =>
  Own s "self._job" "IMapIterator" y fun j =>
  Got (DropFrom c j w s) y fun _ s =>
  Got (fun z : R V => z = (.ok .none, told [("self._pool", .none)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem imEnd_iff  {w s y} : ImEnd   w s y ↔ y = imEnd  w s := by
  unfold ImEnd  imEnd
  mp

/-- `self._cond.notify()` -/
def wake : M V := do
  let c ← ownA "self._cond" "IMapIterator"
  method "notify" c []
def Wake   (w : World) (s : S) (y : R V) : Prop := Own s "self._cond" "IMapIterator" y fun c =>
  Method "notify" c [] [] w s y
theorem wake_iff  {w s y} : Wake   w s y ↔ y = wake  w s := by
  unfold Wake  wake
  mp

/-- The item that is next goes to the others, with those that have waited for it; another one waits in unsorted. With the last one the job ends. -/
def imSet (n : Nat) (i obj : V) : M V := do
  let c ← ownA "self._cond" "IMapIterator"
  withM (return .none) c (fun _ => (do let a ← ownA "self._index" "IMapIterator"; let b ← Wb.eqV a i; let _ ← ifV b (do let _ ← addItem obj; let _ ← drained n; wake) (do let d ← ownA "self._unsorted" "IMapIterator"; Sc.setAt d i obj); let b ← full; ifV b (imEnd) (return .none)))
def ImSetAt (n : Nat) (i obj : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._cond" "IMapIterator" y fun c =>
  WithM (fun s x => x = (.ok .none, s)) c (fun _ s x => Own s "self._index" "IMapIterator" x fun a =>
  Got (Wb.EqV a i w s) x fun b s =>
  Got (fun z' => IfV b w s z' (fun s => Got (AddItem obj w s) z' fun _ s =>
  Got (Drained n w s) z' fun _ s =>
  Wake w s z') fun s => Own s "self._unsorted" "IMapIterator" z' fun d =>
  Sc.SetAt d i obj w s z') x fun _ s =>
  Got (Full w s) x fun b s =>
  IfV b w s x (fun s => ImEnd w s x) fun s => x = (.ok .none, s)) w s y
theorem imSet_iff {n : Nat} {i obj : V} {w s y} : ImSetAt n i obj w s y ↔ y = imSet n i obj w s := by
  unfold ImSetAt imSet
  mp

/-- The number of the items is known; when they are all there, the job ends. -/
def imLen (length : V) : M V := do
  let c ← ownA "self._cond" "IMapIterator"
  withM (return .none) c (fun _ => (do let _ ← keep [("self._length", length)]; let b ← full; ifV b (do let _ ← wake; imEnd) (return .none)))
def ImLenAt (length : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._cond" "IMapIterator" y fun c =>
  WithM (fun s x => x = (.ok .none, s)) c (fun _ s x => Got (fun z' : R V => z' = (.ok .none, told [("self._length", length)] s)) x fun _ s =>
  Got (Full w s) x fun b s =>
  IfV b w s x (fun s => Got (Wake w s) x fun _ s =>
  ImEnd w s x) fun s => x = (.ok .none, s)) w s y
theorem imLen_iff {length : V} {w s y} : ImLenAt length w s y ↔ y = imLen length w s := by
  unfold ImLenAt imLen
  mp

/-- Each item goes to the others as it comes. -/
def iuSet (i obj : V) : M V := do
  let c ← ownA "self._cond" "IMapIterator"
  withM (return .none) c (fun _ => (do let _ ← addItem obj; let _ ← wake; let b ← full; ifV b (imEnd) (return .none)))
def IuSetAt (i obj : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._cond" "IMapIterator" y fun c =>
  WithM (fun s x => x = (.ok .none, s)) c (fun _ s x => Got (AddItem obj w s) x fun _ s =>
  Got (Wake w s) x fun _ s =>
  Got (Full w s) x fun b s =>
  IfV b w s x (fun s => ImEnd w s x) fun s => x = (.ok .none, s)) w s y
theorem iuSet_iff {i obj : V} {w s y} : IuSetAt i obj w s y ↔ y = iuSet i obj w s := by
  unfold IuSetAt iuSet
  mp

theorem imSet_settled (i x : V) : Settled fun n => imSet n i x := settled fun n => by
  unfold imSet
  repeat' first | with_reducible exact le_refl _ | exact drain_le _ | refine withM_le (fun _ => ?_) | refine le_bind ?_ (fun _ => ?_) | refine le_ifV ?_ ?_
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
