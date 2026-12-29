import PyLean.TextLibs.Sk.Base

/-! Lib/socket.py:703-809: SocketIO, with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (GiveAt give_iff)

/-- `__init__` (:713-723); a mode that is a text has the "b" when it goes through the check with one, or gets it. -/
def ioModes : List String := ["r", "w", "rw", "rb", "wb", "rwb"]
/-- `repr(v)`: bytes and a bytearray have their text, and the rest is as in the other modules. -/
def reprB (v : V) : M T := match rawIn v with
  | some b => return if kindName v = cs "bytes" then bytesText b else cs "bytearray(" ++ (bytesText b ++ cs ")")
  | none => reprM v
def ReprB {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ b, rawIn v = some b → (kindName v = cs "bytes" → K (bytesText b) s) ∧ (¬kindName v = cs "bytes" → K (cs "bytearray(" ++ (bytesText b ++ cs ")")) s)) ∧ (rawIn v = none → Repr v w s y K)
theorem reprB_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ReprB v w s y K ↔ y = Then (reprB v w s) k := by
  unfold ReprB reprB; rw [opt_two]; cases rawIn v with
  | none => exact repr_iff h
  | some b => dsimp only; by_cases e : kindName v = cs "bytes"
              · rw [if_pos e]; exact Iff.trans ⟨fun l => l.1 e, fun l => ⟨fun _ => l, fun q => absurd e q⟩⟩ (h _ _)
              · rw [if_neg e]; exact Iff.trans ⟨fun l => l.2 e, fun l => ⟨fun q => absurd q e, fun _ => l⟩⟩ (h _ _)
/-- `'%r' % v`: the members of a tuple, also of a subclass, are the arguments, and one is needed. -/
def pctR (k : Kinds) (v : V) : M T := match (k.see v).members with
  | none => reprB v
  | some [] => raise (typeX (cs "not enough arguments for format string (got 0)"))
  | some (a :: l) => do let t ← reprB a; if l = [] then return t else raise (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")")))
def PctR {β : Type} (k : Kinds) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((k.see v).members = none → ReprB v w s y K) ∧ ((k.see v).members = some [] → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
  ∀ a l, (k.see v).members = some (a :: l) → ReprB a w s y fun t s => (l = [] → K t s) ∧ (¬l = [] → y = (.error (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))
theorem pctR_iff {β : Type} {q v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctR q v w s y K ↔ y = Then (pctR q v w s) k := by
  unfold PctR pctR; rcases (q.see v).members with _ | _ | ⟨a, l⟩
  · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => by cases e⟩⟩ (reprB_iff h)
  · exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => by cases e⟩⟩
  · refine Iff.trans ⟨fun g => g.2.2 a l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; exact reprB_iff fun _ _ => by rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
/-- An instance of a subclass of str as the text in it -/
def asText (k : Kinds) (v : V) : V := match k.see v with | .str t => .str t | _ => v
/-- m is what is looked into, and v what is kept. -/
def setMode (o v m : V) : M V := do
  let _ ← setV o "_mode" v
  let _ ← setV o "_reading" (.bool (← inM (st "r") m)); let _ ← setV o "_writing" (.bool (← inM (st "w") m)); let _ ← setV o "_timeout_occurred" (.bool false); return .none
def SetMode (o v m : V) (w : World) (s : S) (y : R V) : Prop := Put o "_mode" v w s y fun s => InAt (.str (cs "r")) m w s y fun b s => Put o "_reading" (.bool b) w s y fun s => InAt (.str (cs "w")) m w s y fun b s => Put o "_writing" (.bool b) w s y fun s =>
  Put o "_timeout_occurred" (.bool false) w s y fun s => y = (.ok .none, s)
theorem setMode_iff {o v m w s y} : SetMode o v m w s y ↔ y = setMode o v m w s := by
  unfold SetMode setMode; simp only [bind_run]; exact put_iff fun _ _ => in_iff fun _ _ => put_iff fun _ _ => in_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def ioInit (a : Kinds × V × V × V) : M V := do
  let (k, o, sock, mode) := a
  let m := asText k mode
  if (← Tm.oneOf m ioModes) = true then do
    let _ ← call "io.RawIOBase.__init__" [o]; let _ ← setV o "_sock" sock
    if (← inM (st "b") m) = true then setMode o mode m else do let m ← Tm.addM m (st "b"); setMode o m m
  else do let t ← pctR k mode; raise (valueX (cs "invalid mode: " ++ t))
/-- m is mode, or the text in it when it is of a subclass of str: such an object stays _mode when it has a "b", and else a str is made of it. -/
def IoInitAt (a : Kinds × V × V × V) (w : World) (s : S) (y : R V) : Prop :=
  let o := a.2.1; let mode := a.2.2.2
  ∀ m, ((∀ t, a.1.see mode = .str t → m = .str t) ∧ ((∀ t, a.1.see mode ≠ .str t) → m = mode)) →
  Tm.OneOf m w y (fun b s => (b = true → On (w.ask "io.RawIOBase.__init__" [o] s) y fun _ s => Put o "_sock" a.2.2.1 w s y fun s => InAt (.str (cs "b")) m w s y fun b s =>
      (b = true → SetMode o mode m w s y) ∧ (¬b = true → Tm.Add m (.str (cs "b")) w s y fun m s => SetMode o m m w s y)) ∧
    (¬b = true → PctR a.1 mode w s y fun t s => y = (.error (valueX (cs "invalid mode: " ++ t)), s))) ["r", "w", "rw", "rb", "wb", "rwb"] s
theorem asText_iff {k : Kinds} {v m : V} : ((∀ t, k.see v = .str t → m = .str t) ∧ ((∀ t, k.see v ≠ .str t) → m = v)) ↔ m = asText k v := by
  unfold asText; cases k.see v <;> simp
theorem ioInit_iff {a w s y} : IoInitAt a w s y ↔ y = ioInit a w s := by
  obtain ⟨k, o, sock, mode⟩ := a
  unfold IoInitAt ioInit ioModes; dsimp only; rw [one_iff fun _ => asText_iff]; simp only [bind_run, ite_run]
  exact Tm.oneOf_iff fun _ _ => if_iff (on_iff fun _ _ => put_iff fun _ _ => in_iff fun _ _ => if_iff setMode_iff (Tm.add_iff fun _ _ => setMode_iff)) (pctR_iff fun _ _ => Iff.rfl)
/-- `raise` in a handler: the same exception goes on. -/
def againX (P : Plat) (e : X) : M V := do if (← blocks P e) = true then return .none else raise e
def AgainX (P : Plat) (e : X) (w : World) (s : S) (y : R V) : Prop := Blocks P e w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s))
theorem againX_iff {P e w s y} : AgainX P e w s y ↔ y = againX P e w s := by unfold AgainX againX; simp only [bind_run, ite_run]; exact blocks_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def timedOutX : X := builtinX "OSError" [] (cs "cannot read from timed out object")
/-- `readinto` (:725-745); a TimeoutError is an OSError, and the first handler takes it. -/
def readintoM (a : Plat × V × V) : M V := do
  let (P, o, b) := a
  let _ ← meth o "_checkClosed"; let _ ← meth o "_checkReadable"
  if (← truthM (← readP o "_timeout_occurred")) = true then raise timedOutX
  else tryX (do meth (← readP o "_sock") "recv_into" [b]) ["OSError"] fun e => if e.is "TimeoutError" = true then do let _ ← setV o "_timeout_occurred" (.bool true); raise e else againX P e
def ReadintoAt (a : Plat × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.2.1 "_checkClosed" [] w s y fun _ s => Meth a.2.1 "_checkReadable" [] w s y fun _ s => ReadP a.2.1 "_timeout_occurred" w s y fun t s => Truth t w s y fun b s =>
  (b = true → y = (.error timedOutX, s)) ∧ (¬b = true → Attempt (fun r => ReadP a.2.1 "_sock" w s r fun c s => Meth c "recv_into" [a.2.2] w s r fun v s => r = (.ok v, s)) ["OSError"] y
    (fun e s => (e.is "TimeoutError" = true → Put a.2.1 "_timeout_occurred" (.bool true) w s y fun s => y = (.error e, s)) ∧ (¬e.is "TimeoutError" = true → AgainX a.1 e w s y)) fun v s => y = (.ok v, s))
theorem tryX_end {m : M V} {c h w s} {y : R V} : y = tryX m c h w s ↔ y = Else (m w s) c (fun e s => h e w s) fun v s => (.ok v, s) := by
  have := try_run (m := m) (c := c) (h := h) (w := w) (s := s); rw [← then_pure (r := tryX m c h w s), try_run, then_else]; simp only [then_pure, then_ok]
theorem readinto_iff {a w s y} : ReadintoAt a w s y ↔ y = readintoM a w s := by
  obtain ⟨P, o, b⟩ := a
  unfold ReadintoAt readintoM; simp only [bind_run, ite_run]
  refine meth_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl ?_
  rw [tryX_end]; refine attempt_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => Iff.rfl
  · rw [bind_run]; exact readP_iff fun _ _ => meth_last
  · rw [ite_run]; exact if_iff (by rw [bind_run]; exact put_iff fun _ _ => Iff.rfl) againX_iff
/-- `write` (:747-761); a timeout is an OSError like any other. -/
def writeM (a : Plat × V × V) : M V := do
  let (P, o, b) := a
  let _ ← meth o "_checkClosed"; let _ ← meth o "_checkWritable"
  tryX (do meth (← readP o "_sock") "send" [b]) ["OSError"] (againX P)
def WriteAt (a : Plat × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.2.1 "_checkClosed" [] w s y fun _ s => Meth a.2.1 "_checkWritable" [] w s y fun _ s =>
  Attempt (fun r => ReadP a.2.1 "_sock" w s r fun c s => Meth c "send" [a.2.2] w s r fun v s => r = (.ok v, s)) ["OSError"] y (fun e s => AgainX a.1 e w s y) fun v s => y = (.ok v, s)
theorem write_iff {a w s y} : WriteAt a w s y ↔ y = writeM a w s := by
  obtain ⟨P, o, b⟩ := a
  unfold WriteAt writeM; simp only [bind_run]
  refine meth_iff fun _ _ => meth_iff fun _ _ => ?_
  rw [tryX_end]; exact attempt_iff (fun _ => by rw [bind_run]; exact readP_iff fun _ _ => meth_last) (fun _ _ => againX_iff) fun _ _ => Iff.rfl
/-- `readable`, `writable` and `seekable` (:763-782): what m gives unless the object is closed -/
def openX : X := valueX (cs "I/O operation on closed socket.")
def whenOpen (m : M V) (o : V) : M V := do if (← truthM (← readP o "closed")) = true then raise openX else m
def WhenOpen (o : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.error (valueX (cs "I/O operation on closed socket.")), s)) ∧ (¬b = true → K s)
theorem whenOpen_iff {m o w s y K} (h : ∀ s, K s ↔ y = m w s) : WhenOpen o w s y K ↔ y = whenOpen m o w s := by unfold WhenOpen whenOpen; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (h _)
def readable (o : V) : M V := whenOpen (readP o "_reading") o
def writable (o : V) : M V := whenOpen (readP o "_writing") o
def seekable (o : V) : M V := whenOpen (call "super().seekable" []) o
def FieldAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := WhenOpen o w s y fun s => ReadP o n w s y fun v s => y = (.ok v, s)
def SeekableAt (o : V) (w : World) (s : S) (y : R V) : Prop := WhenOpen o w s y fun s => On (w.ask "super().seekable" [] s) y fun v s => y = (.ok v, s)
theorem readable_iff {o w s y} : FieldAt "_reading" o w s y ↔ y = readable o w s := whenOpen_iff fun _ => Fi.readP_last
theorem writable_iff {o w s y} : FieldAt "_writing" o w s y ↔ y = writable o w s := whenOpen_iff fun _ => Fi.readP_last
theorem seekable_iff {o w s y} : SeekableAt o w s y ↔ y = seekable o w s := whenOpen_iff fun _ => call_end
/-- `fileno` (:784-788) -/
def filenoM (o : V) : M V := do let _ ← meth o "_checkClosed"; meth (← readP o "_sock") "fileno"
def FilenoAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_checkClosed" [] w s y fun _ s => ReadP o "_sock" w s y fun c s => Meth c "fileno" [] w s y fun v s => y = (.ok v, s)
theorem fileno_iff {o w s y} : FilenoAt o w s y ↔ y = filenoM o w s := by unfold FilenoAt filenoM; simp only [bind_run]; exact meth_iff fun _ _ => readP_iff fun _ _ => meth_last
/-- `name` (:790-795) and `mode` (:797-799) -/
def nameM (o : V) : M V := do if (← truthM (← readP o "closed")) = true then return .int (-1) else meth o "fileno"
def NameAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (.int (-1)), s)) ∧ (¬b = true → Meth o "fileno" [] w s y fun v s => y = (.ok v, s))
theorem name_iff {o w s y} : NameAt o w s y ↔ y = nameM o w s := by unfold NameAt nameM; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl meth_last
def modeM (o : V) : M V := readP o "_mode"
def ModeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mode" w s y fun v s => y = (.ok v, s)
theorem mode_iff {o w s y} : ModeAt o w s y ↔ y = modeM o w s := Fi.readP_last
/-- `close` (:801-809) -/
def ioClose (o : V) : M V := do
  if (← truthM (← readP o "closed")) = true then return .none
  else do let _ ← call "io.RawIOBase.close" [o]; let _ ← meth (← readP o "_sock") "_decref_socketios"; let _ ← setV o "_sock" .none; return .none
def IoCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → On (w.ask "io.RawIOBase.close" [o] s) y fun _ s => ReadP o "_sock" w s y fun c s => Meth c "_decref_socketios" [] w s y fun _ s => Put o "_sock" .none w s y fun s => y = (.ok .none, s))
theorem ioClose_iff {o w s y} : IoCloseAt o w s y ↔ y = ioClose o w s := by unfold IoCloseAt ioClose; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
