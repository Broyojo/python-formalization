import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model

/-! Lib/pty.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- openpty() behind os.openpty() (:34-46) -/
def ptmOld (_u : Unit) : L V := do let p ← fn "_open_terminal" [] []; let l ← lift (unpackS 2 p); let d ← fn "os.open" [l.getD 1 .none, .int 2] []; match ← tryL (α := V) (do let i ← fn "import" [st "fcntl", st "ioctl"] []; let u ← fn "import" [st "fcntl", st "I_PUSH"] []; return V.list [i, u]) ["ImportError", "AttributeError"] with | .inl _e => (return V.list [l.getD 0 .none, d]) | .inr q => (do match ← tryL (α := V) (do let _ ← app ((q.members.getD []).getD 0 .none) [d, (q.members.getD []).getD 1 .none, st "ptem"] []; let _ ← app ((q.members.getD []).getD 0 .none) [d, (q.members.getD []).getD 1 .none, st "ldterm"] []; return V.none) ["OSError"] with | .inl _e => (return V.list [l.getD 0 .none, d]) | .inr _v => (return V.list [l.getD 0 .none, d]))
def PtmOld (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_open_terminal" [] s []) y fun p s => UnpackS 2 p w s y fun l s => On (w.ask "os.open" [l.getD 1 .none, .int 2] s []) y fun d s => Caught (fun z' : R V => On (w.ask "import" [st "fcntl", st "ioctl"] s []) z' fun i s => On (w.ask "import" [st "fcntl", st "I_PUSH"] s []) z' fun u s => z' = (.ok (V.list [i, u]), s)) ["ImportError", "AttributeError"] y (fun _e s => y = (.ok (V.list [l.getD 0 .none, d]), s)) (fun q s => Caught (fun z' : R V => Called ((q.members.getD []).getD 0 .none) [d, (q.members.getD []).getD 1 .none, st "ptem"] [] w s z' fun _ s => Called ((q.members.getD []).getD 0 .none) [d, (q.members.getD []).getD 1 .none, st "ldterm"] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["OSError"] y (fun _e s => y = (.ok (V.list [l.getD 0 .none, d]), s)) (fun _v s => y = (.ok (V.list [l.getD 0 .none, d]), s)))
theorem ptmOld_iff {_u w s y} : PtmOld _u w s y ↔ Gives (ptmOld _u) w s y := by
  unfold PtmOld ptmOld; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- openpty() (:26-46) -/
def ptmOpen (_u : Unit) : L V := do match ← tryL (α := V) (fn "os.openpty" [] [] >>= fun r => return r) ["AttributeError", "OSError"] with | .inl _e => (ptmOld ()) | .inr r => (return r)
def PtmOpen (_u : Unit) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.openpty" [] s []) z' fun r s => z' = (.ok (r), s)) ["AttributeError", "OSError"] y (fun _e s => PtmOld () w s y) (fun r s => y = (.ok (r), s))
theorem ptmOpen_iff {_u w s y} : PtmOpen _u w s y ↔ Gives (ptmOpen _u) w s y := by
  unfold PtmOpen ptmOpen; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => ptmOld_iff) (fun _ _ => gives_pure)
/-- The letters and digits behind /dev/pty and /dev/tty, in the order in which they are tried (:50-51) -/
def ptmNames : List V := (cs "pqrstuvwxyzPQRST").flatMap fun x => (cs "0123456789abcdef").map fun y => .str [x, y]
/-- _open_terminal() (:48-58) -/
def ptmFind (_u : Unit) : L V := do let r ← forB (V.list ptmNames) fun x => (optL (hmaText x) (fun t => (do match ← tryL (α := V) (fn "os.open" [.str (cs "/dev/pty" ++ t), .int 2] [] >>= fun d => return d) ["OSError"] with | .inl _e => (return none) | .inr d => (return some (V.list [d, .str (cs "/dev/tty" ++ t)])))) (return none)); optL r (fun v => (return v)) (fail (builtinX "OSError" [] (cs "out of pty devices")))
def PtmFind (_u : Unit) (w : World) (s : S) (y : R V) : Prop := ForB (V.list ptmNames) (fun x s z' => (∀ t, (hmaText x) = some t → Caught (fun z' : R V => On (w.ask "os.open" [.str (cs "/dev/pty" ++ t), .int 2] s []) z' fun d s => z' = (.ok (d), s)) ["OSError"] z' (fun _e s => z' = (.ok (none), s)) (fun d s => z' = (.ok (some (V.list [d, .str (cs "/dev/tty" ++ t)])), s))) ∧ ((hmaText x) = none → z' = (.ok (none), s))) w s y fun r s => (∀ v, r = some v → y = (.ok (v), s)) ∧ (r = none → y = (.error (builtinX "OSError" [] (cs "out of pty devices")), s))
theorem ptmFind_iff {_u w s y} : PtmFind _u w s y ↔ Gives (ptmFind _u) w s y := by
  unfold PtmFind ptmFind; exact forB_iff (fun _ _ _ => optL_iff (fun _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- `pid == CHILD` -/
def ptmChild (p : V) : L Bool := do let b ← lift (eqNum p 0); lift (truthM b) >>= fun b => return b
def PtmChild (p : V) (w : World) (s : S) (y : R Bool) : Prop := EqNum p 0 w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem ptmChild_iff {p w s y} : PtmChild p w s y ↔ Gives (ptmChild p) w s y := by
  unfold PtmChild ptmChild; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- fork() behind os.forkpty() (:77-87) -/
def ptmPair (_u : Unit) : L V := do let p ← fn "openpty" [] []; let l ← lift (unpackS 2 p); let p ← fn "os.fork" [] []; let b ← ptmChild p; if b = true then do let _ ← fn "os.close" [l.getD 0 .none] []; let _ ← fn "os.login_tty" [l.getD 1 .none] []; return V.list [p, l.getD 0 .none] else do let _ ← fn "os.close" [l.getD 1 .none] []; return V.list [p, l.getD 0 .none]
def PtmPair (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "openpty" [] s []) y fun p s => UnpackS 2 p w s y fun l s => On (w.ask "os.fork" [] s []) y fun p s => Behind (PtmChild p w s) y fun b s => (b = true → On (w.ask "os.close" [l.getD 0 .none] s []) y fun _ s => On (w.ask "os.login_tty" [l.getD 1 .none] s []) y fun _ s => y = (.ok (V.list [p, l.getD 0 .none]), s)) ∧ (¬b = true → On (w.ask "os.close" [l.getD 1 .none] s []) y fun _ s => y = (.ok (V.list [p, l.getD 0 .none]), s))
theorem ptmPair_iff {_u w s y} : PtmPair _u w s y ↔ Gives (ptmPair _u) w s y := by
  unfold PtmPair ptmPair; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ptmChild_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `try: os.setsid() except OSError: pass` (:71-75) -/
def ptmLead (_u : Unit) : L V := do match ← tryL (α := V) (fn "os.setsid" [] [] >>= fun v => return v) ["OSError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def PtmLead (_u : Unit) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.setsid" [] s []) z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem ptmLead_iff {_u w s y} : PtmLead _u w s y ↔ Gives (ptmLead _u) w s y := by
  unfold PtmLead ptmLead; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- fork() (:61-87) -/
def ptmFork (_u : Unit) : L V := do match ← tryL (α := (List V)) (do let p ← fn "os.forkpty" [] []; lift (unpackS 2 p) >>= fun l => return l) ["AttributeError", "OSError"] with | .inl _e => (ptmPair ()) | .inr l => (do let b ← ptmChild (l.getD 0 .none); if b = true then do let _ ← ptmLead (); return V.list l else return V.list l)
def PtmFork (_u : Unit) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R (List V) => On (w.ask "os.forkpty" [] s []) z' fun p s => UnpackS 2 p w s z' fun l s => z' = (.ok (l), s)) ["AttributeError", "OSError"] y (fun _e s => PtmPair () w s y) (fun l s => Behind (PtmChild (l.getD 0 .none) w s) y fun b s => (b = true → Behind (PtmLead () w s) y fun _ s => y = (.ok (V.list l), s)) ∧ (¬b = true → y = (.ok (V.list l), s)))
theorem ptmFork_iff {_u w s y} : PtmFork _u w s y ↔ Gives (ptmFork _u) w s y := by
  unfold PtmFork ptmFork; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (fun _ _ => ptmPair_iff) (fun _ _ => behind_iff (fun _ => ptmChild_iff) fun _ _ => gives_if (behind_iff (fun _ => ptmLead_iff) fun _ _ => gives_pure) (gives_pure))
/-- _read(fd) (:89-91) -/
def ptmRead (d : V) : L V := fn "os.read" [d, .int 1024] [] >>= fun r => return r
def PtmRead (d : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.read" [d, .int 1024] s []) y fun r s => y = (.ok (r), s)
theorem ptmRead_iff {d w s y} : PtmRead d w s y ↔ Gives (ptmRead d) w s y := by
  unfold PtmRead ptmRead; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

/-- The truth of `m == x`; None, a number, a text or a container leaves the answer to an object -/
def ptmEq (m x : V) : L Bool := do if isObj m = true then do let b ← lift (eqZ m x); lift (truthM b) >>= fun b => return b else do let b ← lift (eqZ x m); lift (truthM b) >>= fun b => return b
def PtmEq (m x : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj m = true → EqZ w y m x s fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬(isObj m = true) → EqZ w y x m s fun b s => Truth b w s y fun b s => y = (.ok (b), s))
theorem ptmEq_iff {m x w s y} : PtmEq m x w s y ↔ Gives (ptmEq m x) w s y := by
  unfold PtmEq ptmEq; exact gives_if (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- The members of a tuple or list -/
def ptmSeq (v : V) : Option (List V) := match kdOf v with | .tup l | .lst l => some l | _ => none
/-- `x in v`: a member that is x itself, or one that is equal -/
def ptmIn (x v : V) : L Bool := optL (ptmSeq v) (fun l => (do let r ← forB (V.list l) fun m => (do if m = x then return some x else do let b ← ptmEq m x; return (if b = true then some x else none)); return r.isSome)) (do if (hmaText v).isSome && (hmaText x).isNone = true then do if isObj x = true then fail badShape else fail (typeX (cs "'in <string>' requires string as left operand, not " ++ kindName x)) else lift (inM x v) >>= fun b => return b)
def PtmIn (x v : V) (w : World) (s : S) (y : R Bool) : Prop := (∀ l, (ptmSeq v) = some l → ForB (V.list l) (fun m s z' => (m = x → z' = (.ok (some x), s)) ∧ (¬m = x → Behind (PtmEq m x w s) z' fun b s => z' = (.ok ((if b = true then some x else none)), s))) w s y fun r s => y = (.ok (r.isSome), s)) ∧ ((ptmSeq v) = none → ((hmaText v).isSome && (hmaText x).isNone = true → (isObj x = true → y = (.error badShape, s)) ∧ (¬(isObj x = true) → y = (.error (typeX (cs "'in <string>' requires string as left operand, not " ++ kindName x)), s))) ∧ (¬((hmaText v).isSome && (hmaText x).isNone = true) → InAt x v w s y fun b s => y = (.ok (b), s)))
theorem ptmIn_iff {x v w s y} : PtmIn x v w s y ↔ Gives (ptmIn x v) w s y := by
  unfold PtmIn ptmIn; exact optL_iff (fun _ => forB_iff (fun _ _ _ => gives_if (gives_pure) (behind_iff (fun _ => ptmEq_iff) fun _ _ => gives_pure)) fun _ _ => gives_pure) (gives_if (gives_if (gives_raise) (gives_raise)) (step_iff (fun _ h => in_iff h) fun _ _ => gives_pure))
structure PtmCopyBy where
  fd : V
  read : Option V := none
  input : Option V := none
/-- What _copy() holds: may it still read its standard input, and still write, and what has been read from there (i) and from the terminal (o) -/
structure PtmSt where
  inOk : V
  outOk : V
  i : V
  o : V
structure PtmFns where
  fd : V
  read : V
  input : V
/-- f(d) for a function that reads; _read is the one of this module -/
def ptmUse (f d : V) : L V := do if f = cls "_read" then ptmRead d else app f [d] [] >>= fun r => return r
def PtmUse (f d : V) (w : World) (s : S) (y : R V) : Prop := (f = cls "_read" → PtmRead d w s y) ∧ (¬(f = cls "_read") → Called f [d] [] w s y fun r s => y = (.ok (r), s))
theorem ptmUse_iff {f d w s y} : PtmUse f d w s y ↔ Gives (ptmUse f d) w s y := by
  unfold PtmUse ptmUse; exact gives_if (ptmRead_iff) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- `v and len(b) < high_waterlevel` -/
def ptmShort (v b : V) : L Bool := do let t ← lift (truthM v); if t = true then do let n ← lift (lenZ b); return decide (n < 4096) else return false
def PtmShort (v b : V) (w : World) (s : S) (y : R Bool) : Prop := Truth v w s y fun t s => (t = true → LenZ b w s y fun n s => y = (.ok (decide (n < 4096)), s)) ∧ (¬t = true → y = (.ok (false), s))
theorem ptmShort_iff {v b w s y} : PtmShort v b w s y ↔ Gives (ptmShort v b) w s y := by
  unfold PtmShort ptmShort; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `v and len(b) > 0` -/
def ptmFull (v b : V) : L Bool := do let t ← lift (truthM v); if t = true then do let n ← lift (lenZ b); return decide (0 < n) else return false
def PtmFull (v b : V) (w : World) (s : S) (y : R Bool) : Prop := Truth v w s y fun t s => (t = true → LenZ b w s y fun n s => y = (.ok (decide (0 < n)), s)) ∧ (¬t = true → y = (.ok (false), s))
theorem ptmFull_iff {v b w s y} : PtmFull v b w s y ↔ Gives (ptmFull v b) w s y := by
  unfold PtmFull ptmFull; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (gives_pure)
/-- rfds and wfds for select() (:116-125) -/
def ptmAsk (d : V) (q : PtmSt) : L (List V × List V) := do let x ← ptmShort q.inOk q.i; let z ← ptmShort q.outOk q.o; let u ← ptmFull q.outOk q.o; let n ← lift (lenZ q.i); return ((if x = true then [.int 0] else []) ++ (if z = true then [d] else []), (if u = true then [.int 1] else []) ++ (if 0 < n then [d] else []))
def PtmAsk (d : V) (q : PtmSt) (w : World) (s : S) (y : R (List V × List V)) : Prop := Behind (PtmShort q.inOk q.i w s) y fun x s => Behind (PtmShort q.outOk q.o w s) y fun z s => Behind (PtmFull q.outOk q.o w s) y fun u s => LenZ q.i w s y fun n s => y = (.ok (((if x = true then [.int 0] else []) ++ (if z = true then [d] else []), (if u = true then [.int 1] else []) ++ (if 0 < n then [d] else []))), s)
theorem ptmAsk_iff {d q w s y} : PtmAsk d q w s y ↔ Gives (ptmAsk d q) w s y := by
  unfold PtmAsk ptmAsk; exact behind_iff (fun _ => ptmShort_iff) fun _ _ => behind_iff (fun _ => ptmShort_iff) fun _ _ => behind_iff (fun _ => ptmFull_iff) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure
/-- t[n:] -/
def ptmFrom (t : T) (n : Int) : T := if n < 0 then t.drop (t.length + n).toNat else t.drop n.toNat
/-- `b[v:]` for a v that is the number n -/
def ptmCut (b v : V) (n : Int) : L V := optL (hmaText b) (fun t => (return .str (ptmFrom t n))) (do if kindName b ∈ [cs "int", cs "bool", cs "float", cs "NoneType"] then fail (typeX (cs "'" ++ kindName b ++ cs "' object is not subscriptable")) else lift (tailM b v n) >>= fun t => return t)
def PtmCut (b v : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText b) = some t → y = (.ok (.str (ptmFrom t n)), s)) ∧ ((hmaText b) = none → (kindName b ∈ [cs "int", cs "bool", cs "float", cs "NoneType"] → y = (.error (typeX (cs "'" ++ kindName b ++ cs "' object is not subscriptable")), s)) ∧ (¬(kindName b ∈ [cs "int", cs "bool", cs "float", cs "NoneType"]) → TailM b v n w s y fun t s => y = (.ok (t), s)))
theorem ptmCut_iff {b v n w s y} : PtmCut b v n w s y ↔ Gives (ptmCut b v n) w s y := by
  unfold PtmCut ptmCut; exact optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (step_iff (fun _ h => tailM_iff h) fun _ _ => gives_pure))
/-- `n = os.write(d, b); b = b[n:]`, which gives b -/
def ptmPut (d b : V) : L V := do let v ← fn "os.write" [d, b] []; optL (numOf v) (fun n => (ptmCut b v n >>= fun t => return t)) (fail badShape)
def PtmPut (d b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.write" [d, b] s []) y fun v s => (∀ n, (numOf v) = some n → Behind (PtmCut b v n w s) y fun t s => y = (.ok (t), s)) ∧ ((numOf v) = none → y = (.error badShape, s))
theorem ptmPut_iff {d b w s y} : PtmPut d b w s y ↔ Gives (ptmPut d b) w s y := by
  unfold PtmPut ptmPut; exact step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => ptmCut_iff) fun _ _ => gives_pure) (gives_raise)
/-- :129-134, where f is wfds: what stdout_avail and o_buf are then -/
def ptmShow (f : V) (q : PtmSt) : L (V × V) := do let b ← ptmIn (.int 1) f; if b = true then do match ← tryL (α := V) (ptmPut (.int 1) q.o >>= fun t => return t) ["OSError"] with | .inl _e => (return (.bool false, q.o)) | .inr t => (return (q.outOk, t)) else return (q.outOk, q.o)
def PtmShow (f : V) (q : PtmSt) (w : World) (s : S) (y : R (V × V)) : Prop := Behind (PtmIn (.int 1) f w s) y fun b s => (b = true → Caught (fun z' : R V => Behind (PtmPut (.int 1) q.o w s) z' fun t s => z' = (.ok (t), s)) ["OSError"] y (fun _e s => y = (.ok ((.bool false, q.o)), s)) (fun t s => y = (.ok ((q.outOk, t)), s))) ∧ (¬b = true → y = (.ok ((q.outOk, q.o)), s))
theorem ptmShow_iff {f q w s y} : PtmShow f q w s y ↔ Gives (ptmShow f q) w s y := by
  unfold PtmShow ptmShow; exact behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (caught_iff (fun _ => behind_iff (fun _ => ptmPut_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- :139-142 -/
def ptmData (a : PtmFns) : L V := do match ← tryL (α := V) (ptmUse a.read a.fd >>= fun d => return d) ["OSError"] with | .inl _e => (return bytesV []) | .inr d => (return d)
def PtmData (a : PtmFns) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (PtmUse a.read a.fd w s) z' fun d s => z' = (.ok (d), s)) ["OSError"] y (fun _e s => y = (.ok (bytesV []), s)) (fun d s => y = (.ok (d), s))
theorem ptmData_iff {a w s y} : PtmData a w s y ↔ Gives (ptmData a) w s y := by
  unfold PtmData ptmData; exact caught_iff (fun _ => behind_iff (fun _ => ptmUse_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- :148-150, where f is wfds and b is i_buf -/
def ptmSend (d f b : V) : L V := do let x ← ptmIn d f; if x = true then ptmPut d b >>= fun t => return t else return b
def PtmSend (d f b : V) (w : World) (s : S) (y : R V) : Prop := Behind (PtmIn d f w s) y fun x s => (x = true → Behind (PtmPut d b w s) y fun t s => y = (.ok (t), s)) ∧ (¬x = true → y = (.ok (b), s))
theorem ptmSend_iff {d f b w s y} : PtmSend d f b w s y ↔ Gives (ptmSend d f b) w s y := by
  unfold PtmSend ptmSend; exact behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (behind_iff (fun _ => ptmPut_iff) fun _ _ => gives_pure) (gives_pure)
/-- :148-156, where r is rfds and f is wfds -/
def ptmRest (a : PtmFns) (r f : V) (q : PtmSt) : L (PtmSt ⊕ V) := do let i ← ptmSend a.fd f q.i; let b ← lift (truthM q.inOk); if b = true then do let x ← ptmIn (.int 0) r; if x = true then do let d ← ptmUse a.input (.int 0); let t ← lift (truthM d); if t = true then do let v ← lift (plusM "+=" i d); return .inl { q with i := v } else return .inl { q with i := i, inOk := .bool false } else return .inl { q with i := i } else return .inl { q with i := i }
def PtmRest (a : PtmFns) (r f : V) (q : PtmSt) (w : World) (s : S) (y : R (PtmSt ⊕ V)) : Prop := Behind (PtmSend a.fd f q.i w s) y fun i s => Truth q.inOk w s y fun b s => (b = true → Behind (PtmIn (.int 0) r w s) y fun x s => (x = true → Behind (PtmUse a.input (.int 0) w s) y fun d s => Truth d w s y fun t s => (t = true → PlusAt "+=" i d w s y fun v s => y = (.ok (.inl { q with i := v }), s)) ∧ (¬t = true → y = (.ok (.inl { q with i := i, inOk := .bool false }), s))) ∧ (¬x = true → y = (.ok (.inl { q with i := i }), s))) ∧ (¬b = true → y = (.ok (.inl { q with i := i }), s))
theorem ptmRest_iff {a r f q w s y} : PtmRest a r f q w s y ↔ Gives (ptmRest a r f q) w s y := by
  unfold PtmRest ptmRest; exact behind_iff (fun _ => ptmSend_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (behind_iff (fun _ => ptmUse_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)
/-- One turn of the loop of _copy() (:115-156) -/
def ptmTurn (a : PtmFns) (q : PtmSt) : L (PtmSt ⊕ V) := do let p ← ptmAsk a.fd q; let r ← fn "select" [listV p.1, listV p.2, listV []] []; let l ← lift (unpackS 3 r); let o ← ptmShow (l.getD 1 .none) q; let b ← ptmIn a.fd (l.getD 0 .none); if b = true then do let d ← ptmData a; let t ← lift (truthM d); if t = true then do let v ← lift (plusM "+=" o.2 d); ptmRest a (l.getD 0 .none) (l.getD 1 .none) { q with outOk := o.1, o := v } else return .inr .none else ptmRest a (l.getD 0 .none) (l.getD 1 .none) { q with outOk := o.1, o := o.2 }
def PtmTurn (a : PtmFns) (w : World) (q : PtmSt) (s : S) (y : R (PtmSt ⊕ V)) : Prop := Behind (PtmAsk a.fd q w s) y fun p s => On (w.ask "select" [listV p.1, listV p.2, listV []] s []) y fun r s => UnpackS 3 r w s y fun l s => Behind (PtmShow (l.getD 1 .none) q w s) y fun o s => Behind (PtmIn a.fd (l.getD 0 .none) w s) y fun b s => (b = true → Behind (PtmData a w s) y fun d s => Truth d w s y fun t s => (t = true → PlusAt "+=" o.2 d w s y fun v s => PtmRest a (l.getD 0 .none) (l.getD 1 .none) { q with outOk := o.1, o := v } w s y) ∧ (¬t = true → y = (.ok (.inr .none), s))) ∧ (¬b = true → PtmRest a (l.getD 0 .none) (l.getD 1 .none) { q with outOk := o.1, o := o.2 } w s y)
theorem ptmTurn_iff {a w q s y} : PtmTurn a w q s y ↔ Gives (ptmTurn a q) w s y := by
  unfold PtmTurn ptmTurn; exact behind_iff (fun _ => ptmAsk_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => ptmShow_iff) fun _ _ => behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (behind_iff (fun _ => ptmData_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => ptmRest_iff) (gives_pure)) (ptmRest_iff)
/-- _copy() for a master_fd that does not block (:110-156) -/
def ptmLoop (a : PtmFns) : L V := do let x ← lift (neAny a.fd (.int 0)); let z ← lift (neAny a.fd (.int 1)); loop (ptmTurn a) ⟨x, z, bytesV [], bytesV []⟩ >>= fun r => return r
def PtmLoop (a : PtmFns) (w : World) (s : S) (y : R V) : Prop := NeAny a.fd (.int 0) w s y fun x s => NeAny a.fd (.int 1) w s y fun z s => Behind (Runs (PtmTurn a w) ⟨x, z, bytesV [], bytesV []⟩ s) y fun r s => y = (.ok (r), s)
theorem ptmLoop_iff {a w s y} : PtmLoop a w s y ↔ Gives (ptmLoop a) w s y := by
  unfold PtmLoop ptmLoop; exact step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => neAny_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := PtmTurn _ w) (step := ptmTurn _) fun _ _ _ => ptmTurn_iff) fun _ _ => gives_pure
/-- _copy(master_fd, master_read=_read, stdin_read=_read) (:93-156) -/
def ptmCopy (a : PtmCopyBy) : L V := do let f := dflt a.read (cls "_read"); let g := dflt a.input (cls "_read"); let b ← fn "os.get_blocking" [a.fd] []; let b ← lift (truthM b); if b = true then do let _ ← fn "os.set_blocking" [a.fd, .bool false] []; match ← tryL (α := V) (fn "_copy" [a.fd] [(cs "master_read", f), (cs "stdin_read", g)] >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← fn "os.set_blocking" [a.fd, .bool true] (handling e); fail e) | .inr _v => (do let _ ← fn "os.set_blocking" [a.fd, .bool true] []; return V.none) else ptmLoop ⟨a.fd, f, g⟩
def PtmCopy (a : PtmCopyBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.read (cls "_read") f → ∀ g, Arg a.input (cls "_read") g → On (w.ask "os.get_blocking" [a.fd] s []) y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "os.set_blocking" [a.fd, .bool false] s []) y fun _ s => Caught (fun z' : R V => On (w.ask "_copy" [a.fd] s [(cs "master_read", f), (cs "stdin_read", g)]) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => On (w.ask "os.set_blocking" [a.fd, .bool true] s (handling e)) y fun _ s => y = (.error e, s)) (fun _v s => On (w.ask "os.set_blocking" [a.fd, .bool true] s []) y fun _ s => y = (.ok (V.none), s))) ∧ (¬b = true → PtmLoop ⟨a.fd, f, g⟩ w s y)
theorem ptmCopy_iff {a w s y} : PtmCopy a w s y ↔ Gives (ptmCopy a) w s y := by
  unfold PtmCopy ptmCopy; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (ptmLoop_iff)))
structure PtmSpawnBy where
  argv : V
  read : Option V := none
  input : Option V := none
/-- `if isinstance(argv, str): argv = (argv,)` (:160-161) -/
def ptmArgv (v : V) : V := if (hmaText v).isSome = true then V.list [v] else v
/-- The arguments of `*v` -/
def ptmArgs (v : V) : L (List V) := do if isObj v = true then (forL v [] fun k m => (return k ++ [m])) >>= fun k => return k else lift (argsM v) >>= fun k => return k
def PtmArgs (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (isObj v = true → For v [] (fun k m s z' => z' = (.ok (k ++ [m]), s)) w s y fun k s => y = (.ok (k), s)) ∧ (¬(isObj v = true) → ArgsAt v w s y fun k s => y = (.ok (k), s))
theorem ptmArgs_iff {v w s y} : PtmArgs v w s y ↔ Gives (ptmArgs v) w s y := by
  unfold PtmArgs ptmArgs; exact gives_if (for_iff (fun _ _ _ _ => gives_pure) fun _ _ => gives_pure) (step_iff (fun _ h => argsM_iff h) fun _ _ => gives_pure)
/-- `argv[0]` -/
def ptmFirst (v : V) : L V := optL (pairsIn v) (fun l => (optL (l.find? fun p => sameVal p.1 (.int 0)) (fun p => (return p.2)) (fail (builtinX "KeyError" ["LookupError"] (cs "0"))))) (lift (itemAt v 0) >>= fun x => return x)
def PtmFirst (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, (pairsIn v) = some l → (∀ p, (l.find? fun p => sameVal p.1 (.int 0)) = some p → y = (.ok (p.2), s)) ∧ ((l.find? fun p => sameVal p.1 (.int 0)) = none → y = (.error (builtinX "KeyError" ["LookupError"] (cs "0")), s))) ∧ ((pairsIn v) = none → ItemAt v 0 w s y fun x s => y = (.ok (x), s))
theorem ptmFirst_iff {v w s y} : PtmFirst v w s y ↔ Gives (ptmFirst v) w s y := by
  unfold PtmFirst ptmFirst; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_raise)) (step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)
/-- :168-173: the mode when it is to be restored -/
def ptmRaw (_u : Unit) : L (Option V) := do match ← tryL (α := V) (do let m ← fn "tcgetattr" [.int 0] []; let _ ← fn "setraw" [.int 0] []; return m) ["error"] with | .inl _e => (return none) | .inr m => (return some m)
def PtmRaw (_u : Unit) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "tcgetattr" [.int 0] s []) z' fun m s => On (w.ask "setraw" [.int 0] s []) z' fun _ s => z' = (.ok (m), s)) ["error"] y (fun _e s => y = (.ok (none), s)) (fun m s => y = (.ok (some m), s))
theorem ptmRaw_iff {_u w s y} : PtmRaw _u w s y ↔ Gives (ptmRaw _u) w s y := by
  unfold PtmRaw ptmRaw; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `if restore: tcsetattr(STDIN_FILENO, tty.TCSAFLUSH, mode)` -/
def ptmBack (m : Option V) (k : Names) : L Unit := optL m (fun v => (do let _ ← fn "tcsetattr" [.int 0, .int 2, v] k; return ())) (return ())
def PtmBack (m : Option V) (k : Names) (w : World) (s : S) (y : R Unit) : Prop := (∀ v, m = some v → On (w.ask "tcsetattr" [.int 0, .int 2, v] s k) y fun _ s => y = (.ok (()), s)) ∧ (m = none → y = (.ok (()), s))
theorem ptmBack_iff {m k w s y} : PtmBack m k w s y ↔ Gives (ptmBack m k) w s y := by
  unfold PtmBack ptmBack; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- spawn(argv, master_read=_read, stdin_read=_read) (:158-182) -/
def ptmSpawn (a : PtmSpawnBy) : L V := do let f := dflt a.read (cls "_read"); let g := dflt a.input (cls "_read"); let v := ptmArgv a.argv; let _ ← fn "sys.audit" [st "pty.spawn", v] []; let p ← fn "fork" [] []; let l ← lift (unpackS 2 p); let b ← ptmChild (l.getD 0 .none); let _ ← whenL b (do let x ← ptmFirst v; let k ← ptmArgs v; let _ ← fn "os.execlp" (x :: k) []; return ()); let m ← ptmRaw (); match ← tryL (α := V) (fn "_copy" [l.getD 1 .none, f, g] [] >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← ptmBack m (handling e); fail e) | .inr _v => (do let _ ← ptmBack m []; let _ ← fn "close" [l.getD 1 .none] []; let r ← fn "waitpid" [l.getD 0 .none, .int 0] []; lift (itemAt r 1) >>= fun x => return x)
def PtmSpawn (a : PtmSpawnBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.read (cls "_read") f → ∀ g, Arg a.input (cls "_read") g → (let v := ptmArgv a.argv; On (w.ask "sys.audit" [st "pty.spawn", v] s []) y fun _ s => On (w.ask "fork" [] s []) y fun p s => UnpackS 2 p w s y fun l s => Behind (PtmChild (l.getD 0 .none) w s) y fun b s => Behind (WhenL b (fun s z' => Behind (PtmFirst v w s) z' fun x s => Behind (PtmArgs v w s) z' fun k s => On (w.ask "os.execlp" (x :: k) s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (PtmRaw () w s) y fun m s => Caught (fun z' : R V => On (w.ask "_copy" [l.getD 1 .none, f, g] s []) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (PtmBack m (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => Behind (PtmBack m [] w s) y fun _ s => On (w.ask "close" [l.getD 1 .none] s []) y fun _ s => On (w.ask "waitpid" [l.getD 0 .none, .int 0] s []) y fun r s => ItemAt r 1 w s y fun x s => y = (.ok (x), s)))
theorem ptmSpawn_iff {a w s y} : PtmSpawn a w s y ↔ Gives (ptmSpawn a) w s y := by
  unfold PtmSpawn ptmSpawn; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => ptmChild_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => ptmFirst_iff) fun _ _ => behind_iff (fun _ => ptmArgs_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => ptmRaw_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => ptmBack_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => ptmBack_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

