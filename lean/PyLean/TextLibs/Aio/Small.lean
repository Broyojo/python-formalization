import PyLean.TextLibs.Aio.Shown

/-! Lib/asyncio/base_tasks.py, protocols.py and __init__.py, CPython 3.15.2, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### base_tasks.py -/
/-- `i.insert(2, ...)` for the coroutine, and the list i -/
def coroPut (o i : V) : L V := do
  if (← flagL o "_coro") = true then do let c ← rd o "_coro"; let v ← fn "coroutines._format_coroutine" [c]; let f ← rd i "insert"; let t ← lift (fmtA v); let _ ← app f [.int 2, .str (cs "coro=<" ++ (t ++ cs ">"))]; return i else return i
def CoroPut (o i : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_coro" w s) y fun b s => (b = true → ReadP o "_coro" w s y fun c s => On (w.ask "coroutines._format_coroutine" [c] s) y fun v s => ReadP i "insert" w s y fun f s => FmtA v w s y fun t s =>
  Called f [.int 2, .str (cs "coro=<" ++ (t ++ cs ">"))] [] w s y fun _ s => y = (.ok i, s)) ∧ (¬b = true → y = (.ok i, s))
theorem coroPut_iff {o i w s y} : CoroPut o i w s y ↔ Gives (coroPut o i) w s y := by unfold CoroPut coroPut; sk1
/-- What is behind the first part of the list i -/
def taskParts (o i : V) : L V := do
  let f ← rd i "insert"; let n ← me o "get_name"; let t ← lift (pctRep n); let _ ← app f [.int 1, .str (cs "name=" ++ t)]
  if (← rd o "_fut_waiter") = .none then coroPut o i else do let f ← rd i "insert"; let u ← rd o "_fut_waiter"; let t ← lift (repA u); let _ ← app f [.int 2, .str (cs "wait_for=" ++ t)]; coroPut o i
def TaskParts (o i : V) (w : World) (s : S) (y : R V) : Prop := ReadP i "insert" w s y fun f s => MethK o "get_name" [] [] w s y fun n s => PctRep n w s y fun t s => Called f [.int 1, .str (cs "name=" ++ t)] [] w s y fun _ s => ReadP o "_fut_waiter" w s y fun u s =>
  (u = .none → CoroPut o i w s y) ∧ (¬u = .none → ReadP i "insert" w s y fun f s => ReadP o "_fut_waiter" w s y fun u s => RepW w y .whole u s fun t s => Called f [.int 2, .str (cs "wait_for=" ++ t)] [] w s y fun _ s => CoroPut o i w s y)
theorem taskParts_iff {o i w s y} : TaskParts o i w s y ↔ Gives (taskParts o i) w s y := by unfold TaskParts taskParts; sk1 <;> exact coroPut_iff
def taskInfo (o : V) : L V := do
  let i ← fn "base_futures._future_repr_info" [o]
  if (← is (← me o "cancelling")) = true then do
    if (← is (← me o "done")) = true then taskParts o i else do let _ ← lift (cellPut i 0 (.str (cs "cancelling"))); taskParts o i
  else taskParts o i
def TaskInfoAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "base_futures._future_repr_info" [o] s) y fun i s => MethK o "cancelling" [] [] w s y fun c s => Truth c w s y fun b s =>
  (b = true → MethK o "done" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → TaskParts o i w s y) ∧ (¬d = true → CellPut i 0 (.str (cs "cancelling")) w s y fun s => TaskParts o i w s y)) ∧ (¬b = true → TaskParts o i w s y)
theorem taskInfo_iff {o w s y} : TaskInfoAt o w s y ↔ Gives (taskInfo o) w s y := by
  unfold TaskInfoAt taskInfo; sk1 <;> first | exact taskParts_iff | exact step_iff (K := fun _ s => TaskParts o _ w s y) (fun _ h => cellPut_iff h) fun _ _ => taskParts_iff
/-- One turn of a while of _task_get_stack(); q is limit, the frame or traceback, and the frames so far. next is the attribute with the next one; one says what is kept of it. -/
def backTurn (next : String) (one : V → L V) (q : V × V × List V) : L ((V × V × List V) ⊕ List V) := do
  if q.2.1 = .none then return .inr q.2.2 else do
    if q.1 = .none then do let f ← one q.2.1; let n ← rd q.2.1 next; return .inl (q.1, n, q.2.2 ++ [f]) else do
      if (← is (← lift (loM q.1 (.int 0)))) = true then return .inr q.2.2 else do let l ← lift (lessOne q.1); let f ← one q.2.1; let n ← rd q.2.1 next; return .inl (l, n, q.2.2 ++ [f])
def BackTurn (next : String) (One : V → World → S → R V → Prop) (w : World) (q : V × V × List V) (s : S) (y : R ((V × V × List V) ⊕ List V)) : Prop := (q.2.1 = .none → y = (.ok (.inr q.2.2), s)) ∧ (¬q.2.1 = .none →
  (q.1 = .none → Behind (One q.2.1 w s) y fun f s => ReadP q.2.1 next w s y fun n s => y = (.ok (.inl (q.1, n, q.2.2 ++ [f])), s)) ∧ (¬q.1 = .none → LoM q.1 (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr q.2.2), s)) ∧
    (¬b = true → LessOne q.1 w s y fun l s => Behind (One q.2.1 w s) y fun f s => ReadP q.2.1 next w s y fun n s => y = (.ok (.inl (l, n, q.2.2 ++ [f])), s))))
theorem backTurn_iff {next One} {one : V → L V} (h : ∀ {v w s y}, One v w s y ↔ Gives (one v) w s y) {w q s y} : BackTurn next One w q s y ↔ Gives (backTurn next one q) w s y := by
  unfold BackTurn backTurn; sk1 <;> (refine behind_iff (fun _ => h) fun _ _ => ?_; sk1)
/-- A frame is kept itself; of a traceback its tb_frame. -/
def ownFrame (v : V) : L V := return v
def OwnFrame (v : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok v, s)
/-- The coroutine's frame: cr_frame, gi_frame or ag_frame, the first that is there, or None -/
def firstFrame (o : V) : List String → L V
  | [] => return .none
  | n :: l => do let c ← rd o "_coro"; if (← tryA c n) = none then firstFrame o l else do let c ← rd o "_coro"; let v ← rd c n; return v
def FirstFrame (o : V) : List String → World → S → R V → Prop
  | [], _, s, y => y = (.ok .none, s)
  | n :: l, w, s, y => ReadP o "_coro" w s y fun c s => Behind (TryA c n w s) y fun a s => (a = none → FirstFrame o l w s y) ∧ (¬a = none → ReadP o "_coro" w s y fun c s => ReadP c n w s y fun v s => y = (.ok v, s))
theorem firstFrame_iff {o w} : ∀ {l s y}, FirstFrame o l w s y ↔ Gives (firstFrame o l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => by unfold FirstFrame firstFrame; sk1; exact firstFrame_iff
/-- a is task and limit. -/
def taskStack (a : V × V) : L V := do
  let f ← firstFrame a.1 ["cr_frame", "gi_frame", "ag_frame"]
  if f = .none then do
    if (← rd a.1 "_exception") = .none then do let v ← lift (newOf []); return v
    else do let e ← rd a.1 "_exception"; let t ← rd e "__traceback__"; let l ← loop (backTurn "tb_next" (readOf "tb_frame")) (a.2, t, []); let v ← lift (newOf l); return v
  else do let l ← loop (backTurn "f_back" ownFrame) (a.2, f, []); let v ← lift (newOf l.reverse); return v
def TaskStackAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FirstFrame a.1 ["cr_frame", "gi_frame", "ag_frame"] w s) y fun f s =>
  (f = .none → ReadP a.1 "_exception" w s y fun e s => (e = .none → NewOf [] s y fun v s => y = (.ok v, s)) ∧ (¬e = .none → ReadP a.1 "_exception" w s y fun e s => ReadP e "__traceback__" w s y fun t s =>
    Behind (Runs (BackTurn "tb_next" (ReadOfAt "tb_frame") w) (a.2, t, []) s) y fun l s => NewOf l s y fun v s => y = (.ok v, s))) ∧
  (¬f = .none → Behind (Runs (BackTurn "f_back" OwnFrame w) (a.2, f, []) s) y fun l s => NewOf l.reverse s y fun v s => y = (.ok v, s))
theorem taskStack_iff {a w s y} : TaskStackAt a w s y ↔ Gives (taskStack a) w s y := by
  unfold TaskStackAt taskStack; refine behind_iff (fun _ => firstFrame_iff) fun _ _ => ?_; sk1
  · refine behind_iff (fun _ => gives_loop (At := BackTurn "tb_next" (ReadOfAt "tb_frame") w) (step := backTurn "tb_next" (readOf "tb_frame")) fun _ _ _ => backTurn_iff readOf_iff) fun _ _ => ?_; sk1
  · refine behind_iff (fun _ => gives_loop (At := BackTurn "f_back" OwnFrame w) (step := backTurn "f_back" ownFrame) fun _ _ _ => backTurn_iff gives_pure) fun _ _ => ?_; sk1
structure PrintArgs where
  task : V
  limit : V
  file : V
/-- One frame f for the list; q is the names that were checked, and the list so far. -/
def frameLine (q : List V × List V) (f : V) : L (List V × List V) := do
  let n ← rd f "f_lineno"; let c ← rd f "f_code"; let p ← rd c "co_filename"; let m ← rd c "co_name"
  if (q.1.any (keyEq p ·)) = true then do let g ← rd f "f_globals"; let l ← fn "linecache.getline" [p, n, g]; return (q.1, q.2 ++ [V.list [p, n, m, l]])
  else do let _ ← fn "linecache.checkcache" [p]; let g ← rd f "f_globals"; let l ← fn "linecache.getline" [p, n, g]; return (q.1 ++ [p], q.2 ++ [V.list [p, n, m, l]])
def FrameLine (w : World) (q : List V × List V) (f : V) (s : S) (y : R (List V × List V)) : Prop := ReadP f "f_lineno" w s y fun n s => ReadP f "f_code" w s y fun c s => ReadP c "co_filename" w s y fun p s => ReadP c "co_name" w s y fun m s =>
  ((q.1.any (keyEq p ·)) = true → ReadP f "f_globals" w s y fun g s => On (w.ask "linecache.getline" [p, n, g] s) y fun l s => y = (.ok (q.1, q.2 ++ [V.list [p, n, m, l]]), s)) ∧
  (¬(q.1.any (keyEq p ·)) = true → On (w.ask "linecache.checkcache" [p] s) y fun _ s => ReadP f "f_globals" w s y fun g s => On (w.ask "linecache.getline" [p, n, g] s) y fun l s => y = (.ok (q.1 ++ [p], q.2 ++ [V.list [p, n, m, l]]), s))
theorem frameLine_iff {q f w s y} : FrameLine w q f s y ↔ Gives (frameLine q f) w s y := by unfold FrameLine frameLine; sk1
/-- The first line, for the exception e and the list l -/
def headText (e : V) (l : List V) : T × T := if l = [] then (cs "No stack for ", []) else if e = .none then (cs "Stack for ", cs " (most recent call last):") else (cs "Traceback for ", cs " (most recent call last):")
def taskPrint (a : PrintArgs) : L V := do
  let q ← me a.task "get_stack" [] [(cs "limit", a.limit)]; let r ← forL q ([], []) frameLine; let e ← rd a.task "_exception"
  let t ← lift (repA a.task); let _ ← fn "print" [.str ((headText e r.2).1 ++ (t ++ (headText e r.2).2))] [(cs "file", a.file)]
  let v ← lift (newOf r.2); let _ ← fn "traceback.print_list" [v] [(cs "file", a.file)]
  if e = .none then return .none else do
    let c ← rd e "__class__"; let i ← fn "traceback.format_exception_only" [c, e]; let _ ← forL i () fun _ x => (do let _ ← fn "print" [x] [(cs "file", a.file), (cs "end", .str [])]; return () : L Unit); return .none
def TaskPrintAt (a : PrintArgs) (w : World) (s : S) (y : R V) : Prop := MethK a.task "get_stack" [] [(cs "limit", a.limit)] w s y fun q s => For q ([], []) (FrameLine w) w s y fun r s => ReadP a.task "_exception" w s y fun e s =>
  RepW w y .whole a.task s fun t s => On (w.ask "print" [.str ((if r.2 = [] then (cs "No stack for ", []) else if e = .none then (cs "Stack for ", cs " (most recent call last):") else (cs "Traceback for ", cs " (most recent call last):") : T × T).1 ++
      (t ++ (if r.2 = [] then (cs "No stack for ", []) else if e = .none then (cs "Stack for ", cs " (most recent call last):") else (cs "Traceback for ", cs " (most recent call last):") : T × T).2))] s [(cs "file", a.file)]) y fun _ s =>
  NewOf r.2 s y fun v s => On (w.ask "traceback.print_list" [v] s [(cs "file", a.file)]) y fun _ s => (e = .none → y = (.ok .none, s)) ∧ (¬e = .none → ReadP e "__class__" w s y fun c s => On (w.ask "traceback.format_exception_only" [c, e] s) y fun i s =>
    For i () (fun _ x s r => On (w.ask "print" [x] s [(cs "file", a.file), (cs "end", .str [])]) r fun _ s => r = (.ok (), s)) w s y fun _ s => y = (.ok .none, s))
theorem taskPrint_iff {a w s y} : TaskPrintAt a w s y ↔ Gives (taskPrint a) w s y := by
  unfold TaskPrintAt taskPrint; refine step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => frameLine_iff) fun _ _ => ?_
  unfold headText; sk1

/-! ### protocols.py: the bodies without a statement -/
/-- The body is a docstring: None, whatever the arguments are. -/
def mute (f : Stub) (_ : f.Args) : L V := return .none
def MuteAt (f : Stub) (_ : f.Args) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem mute_iff {f a w s y} : MuteAt f a w s y ↔ Gives (mute f a) w s y := gives_pure
def muteTable : List Stub := [
  ⟨"BaseProtocol.connection_made", false, ["self", "transport"], 2, false, [], false⟩, ⟨"BaseProtocol.connection_lost", false, ["self", "exc"], 2, false, [], false⟩,
  ⟨"BaseProtocol.pause_writing", false, ["self"], 1, false, [], false⟩, ⟨"BaseProtocol.resume_writing", false, ["self"], 1, false, [], false⟩,
  ⟨"Protocol.data_received", false, ["self", "data"], 2, false, [], false⟩, ⟨"Protocol.eof_received", false, ["self"], 1, false, [], false⟩,
  ⟨"BufferedProtocol.get_buffer", false, ["self", "sizehint"], 2, false, [], false⟩, ⟨"BufferedProtocol.buffer_updated", false, ["self", "nbytes"], 2, false, [], false⟩, ⟨"BufferedProtocol.eof_received", false, ["self"], 1, false, [], false⟩,
  ⟨"DatagramProtocol.datagram_received", false, ["self", "data", "addr"], 3, false, [], false⟩, ⟨"DatagramProtocol.error_received", false, ["self", "exc"], 2, false, [], false⟩,
  ⟨"SubprocessProtocol.pipe_data_received", false, ["self", "fd", "data"], 3, false, [], false⟩, ⟨"SubprocessProtocol.pipe_connection_lost", false, ["self", "fd", "exc"], 3, false, [], false⟩, ⟨"SubprocessProtocol.process_exited", false, ["self"], 1, false, [], false⟩]
abbrev sliceV (a b : V) : V := V.list [.meth (cs "slice"), a, b, .none]
/-- The part of a value: of bytes and a bytearray new ones of the same kind, of a text a text -/
def partOf (d : V) (n : Nat) (first : Bool) : Option V := match d with
  | .str t => some (.str (if first = true then t.take n else t.drop n))
  | d => (rawIn d).map fun t => .dict (V.list [.meth (kindName d), .str (if first = true then t.take n else t.drop n)])
/-- `d[:n]` and `d[n:]`: an object is asked. -/
def cutD (d : V) (n : Int) (first : Bool) : L V := if isObj d = true then fn "[]" [d, if first = true then sliceV .none (.int n) else sliceV (.int n) .none] else optL (partOf d n.toNat first) (fun v => return v) (fail badShape)
def CutD (d : V) (n : Int) (first : Bool) (w : World) (s : S) (y : R V) : Prop := (isObj d = true → On (w.ask "[]" [d, if first = true then sliceV .none (.int n) else sliceV (.int n) .none] s) y fun v s => y = (.ok v, s)) ∧ (¬isObj d = true →
  (∀ v, partOf d n.toNat first = some v → y = (.ok v, s)) ∧ (partOf d n.toNat first = none → y = (.error badShape, s)))
theorem cutD_iff {d n b w s y} : CutD d n b w s y ↔ Gives (cutD d n b) w s y := by
  unfold CutD cutD; exact gives_if (last_iff (on_iff fun _ _ => Iff.rfl)) (optL_iff (fun _ => gives_pure) gives_raise)
/-- What has a length and takes no `b[:n] = d`: a text, bytes, a tuple -/
def fixed (b : V) : Bool := match b with | .str _ => true | .nil => true | .cons _ _ => true | b => decide (kindName b = cs "bytes")
/-- `b[:n] = d` -/
def putBuf (b d : V) (n : Int) : L Unit := if isObj b = true then do let _ ← fn "[]=" [b, sliceV .none (.int n), d]; return () else if fixed b = true then fail (typeX (cs "'" ++ (kindName b ++ cs "' object does not support item assignment"))) else fail badShape
def PutBuf (b d : V) (n : Int) (w : World) (s : S) (y : R Unit) : Prop := (isObj b = true → On (w.ask "[]=" [b, sliceV .none (.int n), d] s) y fun _ s => y = (.ok (), s)) ∧ (¬isObj b = true →
  (fixed b = true → y = (.error (typeX (cs "'" ++ (kindName b ++ cs "' object does not support item assignment"))), s)) ∧ (¬fixed b = true → y = (.error badShape, s)))
theorem putBuf_iff {b d n w s y} : PutBuf b d n w s y ↔ Gives (putBuf b d n) w s y := by unfold PutBuf putBuf; sk1
/-- One turn of the while; q is data_len and data. -/
def feedTurn (p : V) (q : Int × V) : L ((Int × V) ⊕ V) := do
  if q.1 = 0 then return .inr .none else do
    let b ← me p "get_buffer" [.int q.1]; let m ← lift (lenZ b)
    if m = 0 then fail (rtX (cs "get_buffer() returned an empty buffer")) else do
      if q.1 ≤ m then do let _ ← putBuf b q.2 q.1; let _ ← me p "buffer_updated" [.int q.1]; return .inr .none
      else do let c ← cutD q.2 m true; let _ ← putBuf b c m; let _ ← me p "buffer_updated" [.int m]; let d ← cutD q.2 m false; let n ← lift (lenZ d); return .inl (n, d)
def FeedTurn (p : V) (w : World) (q : Int × V) (s : S) (y : R ((Int × V) ⊕ V)) : Prop := (q.1 = 0 → y = (.ok (.inr .none), s)) ∧ (¬q.1 = 0 → MethK p "get_buffer" [.int q.1] [] w s y fun b s => LenZ b w s y fun m s =>
  (m = 0 → y = (.error (builtinX "RuntimeError" [] (cs "get_buffer() returned an empty buffer")), s)) ∧ (¬m = 0 → (q.1 ≤ m → Behind (PutBuf b q.2 q.1 w s) y fun _ s => MethK p "buffer_updated" [.int q.1] [] w s y fun _ s => y = (.ok (.inr .none), s)) ∧
    (¬q.1 ≤ m → Behind (CutD q.2 m true w s) y fun c s => Behind (PutBuf b c m w s) y fun _ s => MethK p "buffer_updated" [.int m] [] w s y fun _ s => Behind (CutD q.2 m false w s) y fun d s => LenZ d w s y fun n s => y = (.ok (.inl (n, d)), s))))
theorem feedTurn_iff {p q w s y} : FeedTurn p w q s y ↔ Gives (feedTurn p q) w s y := by
  unfold FeedTurn feedTurn; sk1
  · refine behind_iff (fun _ => putBuf_iff) fun _ _ => ?_; sk1
  · refine behind_iff (fun _ => cutD_iff) fun _ _ => behind_iff (fun _ => putBuf_iff) fun _ _ => ?_; sk1
    refine behind_iff (fun _ => cutD_iff) fun _ _ => ?_; sk1
/-- a is proto and data. -/
def feedProto (a : V × V) : L V := do let n ← lift (lenZ a.2); loop (feedTurn a.1) (n, a.2)
def FeedProtoAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := LenZ a.2 w s y fun n s => Runs (FeedTurn a.1 w) (n, a.2) s y
theorem feedProto_iff {a w s y} : FeedProtoAt a w s y ↔ Gives (feedProto a) w s y := step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_loop (At := FeedTurn a.1 w) (step := feedTurn a.1) fun _ _ _ => feedTurn_iff

/-! ### __init__.py -/
/-- The name is told to be old, and then read from the module m. -/
def oldPolicy (n : V) (m k : String) : L V := do let t ← lift (fmtA n); let _ ← fn "warnings._deprecated" [.str (cs "asyncio." ++ t)] [(cs "remove", V.list [.int 3, .int 16])]; let v ← rd (cls m) k; return v
def OldPolicy (n : V) (m k : String) (w : World) (s : S) (y : R V) : Prop := FmtA n w s y fun t s => On (w.ask "warnings._deprecated" [.str (cs "asyncio." ++ t)] s [(cs "remove", V.list [.int 3, .int 16])]) y fun _ s => ReadP (.meth (cs m)) k w s y fun v s => y = (.ok v, s)
theorem oldPolicy_iff {n m k w s y} : OldPolicy n m k w s y ↔ Gives (oldPolicy n m k) w s y := by unfold OldPolicy oldPolicy; sk1
def noAttr (n : V) : L V := do let t ← lift (repA n); fail (builtinX "AttributeError" [] (cs "module 'asyncio' has no attribute " ++ t))
def NoAttr (n : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole n s fun t s => y = (.error (builtinX "AttributeError" [] (cs "module 'asyncio' has no attribute " ++ t)), s)
theorem noAttr_iff {n w s y} : NoAttr n w s y ↔ Gives (noAttr n) w s y := by unfold NoAttr noAttr; sk1
/-- `sys.platform == 'win32'` -/
def onWin : L Bool := do let p ← rd sysV "platform"; let b ← lift (eqZ p (.str (cs "win32"))); let b ← is b; return b
def OnWin (w : World) (s : S) (y : R Bool) : Prop := ReadP sysV "platform" w s y fun p s => EqZ w y p (.str (cs "win32")) s fun b s => Truth b w s y fun b s => y = (.ok b, s)
theorem onWin_iff {w s y} : OnWin w s y ↔ Gives onWin w s y := by unfold OnWin onWin; sk1
/-- A class that only Windows has -/
def winOnly (n : V) (k : String) : L V := do if (← onWin) = true then oldPolicy n "windows_events" k else noAttr n
def WinOnly (n : V) (k : String) (w : World) (s : S) (y : R V) : Prop := Behind (OnWin w s) y fun b s => (b = true → OldPolicy n "windows_events" k w s y) ∧ (¬b = true → NoAttr n w s y)
theorem winOnly_iff {n k w s y} : WinOnly n k w s y ↔ Gives (winOnly n k) w s y := behind_iff (fun _ => onWin_iff) fun _ _ => gives_if oldPolicy_iff noAttr_iff
/-- `DefaultEventLoopPolicy`: first the warning, then the look at the platform -/
def oldDefault (n : V) : L V := do
  let t ← lift (fmtA n); let _ ← fn "warnings._deprecated" [.str (cs "asyncio." ++ t)] [(cs "remove", V.list [.int 3, .int 16])]
  if (← onWin) = true then do let v ← rd (cls "windows_events") "_DefaultEventLoopPolicy"; return v else do let v ← rd (cls "unix_events") "_DefaultEventLoopPolicy"; return v
def OldDefault (n : V) (w : World) (s : S) (y : R V) : Prop := FmtA n w s y fun t s => On (w.ask "warnings._deprecated" [.str (cs "asyncio." ++ t)] s [(cs "remove", V.list [.int 3, .int 16])]) y fun _ s => Behind (OnWin w s) y fun b s =>
  (b = true → ReadP (.meth (cs "windows_events")) "_DefaultEventLoopPolicy" w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → ReadP (.meth (cs "unix_events")) "_DefaultEventLoopPolicy" w s y fun v s => y = (.ok v, s))
theorem oldDefault_iff {n w s y} : OldDefault n w s y ↔ Gives (oldDefault n) w s y := by unfold OldDefault oldDefault; sk1; refine behind_iff (fun _ => onWin_iff) fun _ _ => ?_; sk1
def modAttr (n : V) : L V := do
  if (← is (← lift (eqZ n (.str (cs "AbstractEventLoopPolicy"))))) = true then oldPolicy n "events" "_AbstractEventLoopPolicy" else do
    if (← is (← lift (eqZ n (.str (cs "DefaultEventLoopPolicy"))))) = true then oldDefault n else do
      if (← is (← lift (eqZ n (.str (cs "WindowsSelectorEventLoopPolicy"))))) = true then winOnly n "_WindowsSelectorEventLoopPolicy" else do
        if (← is (← lift (eqZ n (.str (cs "WindowsProactorEventLoopPolicy"))))) = true then winOnly n "_WindowsProactorEventLoopPolicy" else noAttr n
def ModAttrAt (n : V) (w : World) (s : S) (y : R V) : Prop := EqZ w y n (.str (cs "AbstractEventLoopPolicy")) s fun b s => Truth b w s y fun b s => (b = true → OldPolicy n "events" "_AbstractEventLoopPolicy" w s y) ∧ (¬b = true →
  EqZ w y n (.str (cs "DefaultEventLoopPolicy")) s fun b s => Truth b w s y fun b s => (b = true → OldDefault n w s y) ∧ (¬b = true → EqZ w y n (.str (cs "WindowsSelectorEventLoopPolicy")) s fun b s => Truth b w s y fun b s =>
    (b = true → WinOnly n "_WindowsSelectorEventLoopPolicy" w s y) ∧ (¬b = true → EqZ w y n (.str (cs "WindowsProactorEventLoopPolicy")) s fun b s => Truth b w s y fun b s => (b = true → WinOnly n "_WindowsProactorEventLoopPolicy" w s y) ∧ (¬b = true → NoAttr n w s y))))
theorem modAttr_iff {n w s y} : ModAttrAt n w s y ↔ Gives (modAttr n) w s y := by unfold ModAttrAt modAttr; sk1 <;> first | exact oldPolicy_iff | exact oldDefault_iff | exact winOnly_iff | exact noAttr_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
