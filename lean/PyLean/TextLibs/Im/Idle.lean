import PyLean.TextLibs.Im.Calls

/-! Lib/imaplib.py: Idler (:1555-1745), in the frame of Pdb/Out.lean. The state has the attributes of the Idler under "idler.x", and those of its IMAP4 object under "self.x". -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- `self.n` of the Idler; a missing one is an AttributeError with the name of the class of self -/
def idl (n : String) : M V := fun _ s => match s.attrs (cs ("idler." ++ n)) with | some v => (.ok v, s) | none => (.error (noOwn ("self." ++ n) (ownClass "Idler" s)), s)
def Idl {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (∀ v, s.attrs (cs ("idler." ++ n)) = some v → K v) ∧ (s.attrs (cs ("idler." ++ n)) = none →
  (∀ t, s.attrs (cs "self.__class__.__name__") = some (.str t) → y = (.error (noOwn ("self." ++ n) t), s)) ∧ ((∀ t, s.attrs (cs "self.__class__.__name__") ≠ some (.str t)) → y = (.error (noOwn ("self." ++ n) (cs "Idler")), s)))
theorem idl_iff {β : Type} {n w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Idl s n y K ↔ y = Then (idl n w s) k := by
  unfold Idl idl
  cases e : s.attrs (cs ("idler." ++ n)) with
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e' => (by cases e'; exact (h v).2 q), fun e => by cases e⟩⟩
  | none =>
    refine ⟨fun q => ?_, fun q => ⟨fun _ e => (by cases e), fun _ => ?_⟩⟩
    · have q := q.2 rfl
      show y = (.error (noOwn _ (ownClass "Idler" s)), s)
      unfold ownClass
      split
      · rename_i t e'; exact q.1 t e'
      · rename_i e'; exact q.2 fun t h => e' t h
    · replace q : y = (.error (noOwn ("self." ++ n) (ownClass "Idler" s)), s) := q
      unfold ownClass at q
      refine ⟨fun t e' => by rw [e'] at q; exact q, fun e' => ?_⟩
      split at q
      · rename_i t h; exact absurd h (e' t)
      · exact q
/-- `imap = self._imap`: it is there, and it is the IMAP4 object of the state. -/
def imapM : M V := idl "_imap"

/-! ### __init__ (:1563-1573) and __iter__ (:1656-1657) -/
def startIdler (duration : V) : M V := do
  set "idler._duration" duration
  set "idler._deadline" .none
  set "idler._imap" (cls "self")
  set "idler._tag" .none
  set "idler._saved_state" .none
  return .none
def idlerInit (duration : V) : M V := do
  ifV (← hasWord "IDLE" (← im "capabilities")) (if ¬duration = .none then do ifV (← im "sock") (startIdler duration) (raise (errX (cs "duration requires a socket connection"))) else startIdler duration) (raise (errX (cs "Server does not support IMAP4 IDLE")))
def StartIdler (duration : V) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "idler._duration", duration), (cs "idler._deadline", .none), (cs "idler._imap", cls "self"), (cs "idler._tag", .none), (cs "idler._saved_state", .none)])
def IdlerInitAt (duration : V) (w : World) (s : S) (y : R V) : Prop := Im s "capabilities" y fun c => Got (HasWord "IDLE" c w s) y fun r s => IfV r w s y
  (fun s => (¬duration = .none → Im s "sock" y fun k => IfV k w s y (fun s => StartIdler duration s y) fun s => y = (.error (errX (cs "duration requires a socket connection")), s)) ∧ (¬¬duration = .none → StartIdler duration s y))
  fun s => y = (.error (errX (cs "Server does not support IMAP4 IDLE")), s)
theorem idlerInit_iff {d w s y} : IdlerInitAt d w s y ↔ y = idlerInit d w s := by
  unfold idlerInit; simp only [bind_run]
  exact im_iff fun _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => by rw [ite_run]; exact if_iff (by rw [bind_run]; exact im_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) Iff.rfl) fun _ => Iff.rfl
def idlerIter : M V := return cls "idler"

/-! ### __enter__ (:1575-1616) -/
def assertX : X := builtinX "AssertionError" []
/-- `imap._mesg(pre + format(v) + post)` from debug 4 on -/
def sayF (pre : String) (get : M V) : M V := say 4 (do let t ← fmt (← get); return .str (cs pre ++ t))
def SayF (pre : String) (Get : S → R V → (V → S → Prop) → Prop) (w : World) (s : S) (y : R V) : Prop := Say 4 (fun s x => Get s x fun v s => Fmt v w s x fun t s => x = (.ok (.str (cs pre ++ t)), s)) w s y
theorem sayF_iff {pre get Get w s y} (h : ∀ s x K k, (∀ v s, K v s ↔ x = k v s) → (Get s x K ↔ x = Then (get w s) k)) : SayF pre Get w s y ↔ y = sayF pre get w s :=
  say_iff fun _ _ => by simp only [bind_run]; exact h _ _ _ _ fun _ _ => fmt_iff fun _ _ => Iff.rfl
/-- `imap.tagged_commands` and then `self._tag`, for the key of one look into the dict -/
def tagOf : M V := do let _ ← im "tagged_commands"; idl "_tag"
def TagOf {β : Type} (s : S) (y : R β) (K : V → Prop) : Prop := Im s "tagged_commands" y fun _ => Idl s "_tag" y K
theorem tagOf_iff {β : Type} {w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : TagOf s y K ↔ y = Then (tagOf w s) k := by
  unfold tagOf; rw [bind_run, then_then]; exact im_iff fun _ => idl_iff h
/-- The command ended before IDLE began, and the tag is read once for the dict and the KeyError: NO is an error with its data, and another end is an abort with the response. -/
def ended (resp : V) : M V := do
  let tag ← tagOf
  let (typ, data) ← unpack2 (← onSome (← popK "tagged_commands" tag) (fun v => return v) (noKey tag))
  ifV (← cmpM .eq typ (st "NO")) (do let t ← fmt data; raise (errX (cs "idle denied: " ++ t))) (do let t ← fmt resp; raise (abortX (cs "unexpected status response: " ++ t)))
def Ended (resp : V) (w : World) (s : S) (y : R V) : Prop := TagOf s y fun tag => Got (PopK "tagged_commands" tag w s) y fun o s => Got (fun z => OnSome o (fun v => z = (.ok v, s)) (NoKey tag s z)) y fun r s => Unpack2 r w s y fun typ data s =>
  Got (CmpAt .eq typ (st "NO") w s) y fun b s => IfV b w s y (fun s => Fmt data w s y fun t s => y = (.error (errX (cs "idle denied: " ++ t)), s)) fun s => Fmt resp w s y fun t s => y = (.error (abortX (cs "unexpected status response: " ++ t)), s)
theorem ended_iff {r w s y} : Ended r w s y ↔ y = ended r w s := by
  unfold ended; simp only [bind_run]
  refine tagOf_iff fun _ => got_iff (fun _ => popK_iff) fun _ _ => got_iff (fun _ => onSome_iff (fun _ => Iff.rfl) noKey_iff) fun _ _ => unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact fmt_iff fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact fmt_iff fun _ _ => Iff.rfl
/-- `while resp := imap._get_response(): if imap.tagged_commands[self._tag]: ...` -/
def awaitIdle : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let resp ← call "self._get_response"
    ifV resp (do ifV (← atK "tagged_commands" (← tagOf)) (ended resp) (awaitIdle n)) (return .none)
def AwaitIdle (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => On (w.ask "self._get_response" [] s) y fun resp s => IfV resp w s y (fun s => TagOf s y fun tag => Got (AtK "tagged_commands" tag w s) y fun r s => IfV r w s y (fun s => Ended resp w s y) fun s => AwaitIdle w y n s) fun s => y = (.ok .none, s)
theorem await_iff {w y} : ∀ n s, AwaitIdle w y n s ↔ y = awaitIdle n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold AwaitIdle awaitIdle; rw [bind_run]
    exact on_iff fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact tagOf_iff fun _ => got_iff (fun _ => atK_iff) fun _ _ => ifV_iff (fun _ => ended_iff) fun _ => await_iff n _) fun _ => Iff.rfl
theorem await_le : ∀ n, Le (awaitIdle n) (awaitIdle (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_refl _) (await_le n)) (le_refl _)
def beginIdle (n : Nat) : M V := do set "idler._tag" (← call "self._command" [st "IDLE"]); let _ ← awaitIdle n; sayF "idle continuation prompt: " (im "continuation_response")
def BeginIdle (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._command" [st "IDLE"] s) y fun tag s => Got (fun z => AwaitIdle w z n (s.put [(cs "idler._tag", tag)])) y fun _ s =>
  SayF "idle continuation prompt: " (fun s x K => Im s "continuation_response" x (K · s)) w s y
theorem begin_iff {n w s y} : BeginIdle n w s y ↔ y = beginIdle n w s := by
  unfold beginIdle; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => got_iff (fun _ => await_iff _ _) fun _ _ => sayF_iff fun _ _ _ _ h => im_iff fun _ => h _ _
def idlerEnter (n : Nat) : M V := do
  let _ ← imapM
  ifV (← im "_idle_responses") (raise assertX) (do
  ifV (← im "_idle_capture") (raise assertX) (do
  let _ ← sayF "idle start duration=" (idl "_duration")
  set "self._idle_capture" (.bool true)
  let _ ← tryX (beginIdle n) ["BaseException"] fun e => do set "self._idle_capture" (.bool false); raise e
  let d ← idl "_duration"
  let _ ← (if ¬d = .none then do let now ← call "time.monotonic"; set "idler._deadline" (← addM now (← idl "_duration")); return .none else return .none : M V)
  set "idler._saved_state" (← im "state")
  set "self.state" (st "IDLING")
  return cls "idler"))
/-- Responses that wait, or a capture that is on, are an AssertionError. The capture is on before the command goes out, and off again when any exception comes before the server is ready. The deadline is the time of now with the duration, if there is one; the state is kept, and becomes IDLING. The answer is self. -/
def IdlerEnterAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := Idl s "_imap" y fun _ => Im s "_idle_responses" y fun q => IfV q w s y (fun s => y = (.error assertX, s)) fun s => Im s "_idle_capture" y fun c => IfV c w s y (fun s => y = (.error assertX, s)) fun s =>
  Got (SayF "idle start duration=" (fun s x K => Idl s "_duration" x (K · s)) w s) y fun _ s =>
  Got (fun z => Tried (BeginIdle n w (s.put [(cs "self._idle_capture", .bool true)])) ["BaseException"] z (fun e s => z = (.error e, s.put [(cs "self._idle_capture", .bool false)])) fun a s => z = (.ok a, s)) y fun _ s => Idl s "_duration" y fun d =>
  Got (fun z : R V => (¬d = .none → On (w.ask "time.monotonic" [] s) z fun now s => Idl s "_duration" z fun d => Got (AddAt now d w s) z fun t s => z = (.ok .none, s.put [(cs "idler._deadline", t)])) ∧ (¬¬d = .none → z = (.ok .none, s))) y fun _ s =>
  Im s "state" y fun t => y = (.ok (cls "idler"), s.put [(cs "idler._saved_state", t), (cs "self.state", st "IDLING")])
theorem idlerEnter_iff {n w s y} : IdlerEnterAt n w s y ↔ y = idlerEnter n w s := by
  unfold idlerEnter imapM; simp only [bind_run]
  refine idl_iff fun _ => im_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  rw [bind_run]; refine im_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run, set_run, then_ok, try_run]
  refine got_iff (fun _ => sayF_iff fun _ _ _ _ h => idl_iff fun _ => h _ _) fun _ _ => got_iff (fun z => ?_) fun _ _ => idl_iff fun _ => got_iff (fun _ => ?_) fun _ _ => im_iff fun _ => Iff.rfl
  · exact tried_iff (k := fun a s => (.ok a, s)) (fun _ => begin_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  · rw [ite_run]; exact if_iff (by simp only [bind_run, set_run, then_ok]; exact on_iff fun _ _ => idl_iff fun _ => got_iff (fun _ => add_iff) fun _ _ => Iff.rfl) Iff.rfl
theorem enter_le (n : Nat) : Le (idlerEnter n) (idlerEnter (n + 1)) :=
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_try (by decide +kernel) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (await_le n) fun _ => le_refl _) fun _ => le_refl _) fun _ => le_refl _))

/-! ### __exit__ (:1618-1654) -/
/-- The responses that nobody read: each piece goes to `imap._append_untagged(typ, datum)`, and the response is taken away before. -/
def putBack : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    match ← queueA with
    | [] => return .none
    | r :: q => do
      set "self._idle_responses" (V.list q)
      let (typ, data) ← unpack2 r
      let _ ← forV data (fun d => call "self._append_untagged" [typ, d]) n
      putBack n
def PutBack (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => QueueA s y fun l => (l = [] → y = (.ok .none, s)) ∧ ∀ r q, l = r :: q → Unpack2 r w (s.put [(cs "self._idle_responses", V.list q)]) y fun typ data s => Got (ForV data (fun d s y => y = w.ask "self._append_untagged" [typ, d] s) n w s) y fun _ s => PutBack w y n s
theorem putBack_iff {w y} : ∀ n s, PutBack w y n s ↔ y = putBack n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold PutBack putBack; rw [bind_run]
    refine queue_iff fun l => ?_
    cases l with
    | nil => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ _ e => by cases e⟩⟩
    | cons r q =>
      refine Iff.trans ⟨fun h => h.2 r q rfl, fun h => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact h)⟩⟩ ?_
      simp only [bind_run, set_run, then_ok]
      refine unpack2_iff fun _ _ _ => ?_
      simp only [bind_run]
      exact got_iff (fun _ => forV_iff fun _ _ _ => Iff.rfl) fun _ _ => putBack_iff n _
theorem putBack_le : ∀ n, Le (putBack n) (putBack (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun l => by
    cases l with
    | nil => exact le_refl _
    | cons r q => exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forV_le fun _ => le_refl _) fun _ => putBack_le n
/-- `status, [msg] = r`, told from debug 4 on -/
def doneText (r : V) : M V := do
  let (status, l) ← unpack2 r
  match ← unpack 1 l with
  | [msg] => say 4 (do let t ← fmt status; let m ← reprN 9 msg; return .str (cs "idle status: " ++ (t ++ (32 :: m))))
  | _ => raise badShape
def DoneText (r : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 r w s y fun status l s => Got (UnpackAt 1 l w s) y fun m s => (∀ msg, m = [msg] → Say 4 (fun s x => Fmt status w s x fun t s => ReprN w x 9 msg s fun m s => x = (.ok (.str (cs "idle status: " ++ (t ++ (32 :: m)))), s)) w s y) ∧ ((∀ msg, m ≠ [msg]) → y = (.error badShape, s))
theorem doneText_iff {r w s y} : DoneText r w s y ↔ y = doneText r w s := by
  unfold doneText; rw [bind_run]
  refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]
  refine got_iff (fun _ => unpack_iff) fun m _ => ?_
  have h : ∀ status msg s, Say 4 (fun s x => Fmt status w s x fun t s => ReprN w x 9 msg s fun m s => x = (.ok (.str (cs "idle status: " ++ (t ++ (32 :: m)))), s)) w s y ↔ y = say 4 (do let t ← fmt status; let m ← reprN 9 msg; return .str (cs "idle status: " ++ (t ++ (32 :: m)))) w s :=
    fun _ msg s => say_iff fun _ _ => by simp only [bind_run]; exact fmt_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
  match m with
  | [msg] => exact ⟨fun q => (h _ _ _).1 (q.1 msg rfl), fun q => ⟨fun _ e => (by cases e; exact (h _ _ _).2 q), fun e => absurd rfl (e msg)⟩⟩
  | [] => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | _ :: _ :: _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def endIdle : M V := do let _ ← call "self.send" [bytesV (cs "DONE\r\n")]; doneText (← call "self._command_complete" [st "IDLE", ← idl "_tag"])
def EndIdle (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.send" [bytesV (cs "DONE\r\n")] s) y fun _ s => Idl s "_tag" y fun tag => On (w.ask "self._command_complete" [st "IDLE", tag] s) y fun r s => DoneText r w s y
theorem endIdle_iff {w s y} : EndIdle w s y ↔ y = endIdle w s := by unfold endIdle; simp only [bind_run]; exact on_iff fun _ _ => idl_iff fun _ => on_iff fun _ _ => doneText_iff
def idlerExit (n : Nat) (excType : V) : M V := do
  let _ ← imapM
  let _ ← dbg 4 (mesg (st "idle done")) (return .none)
  set "self.state" (← idl "_saved_state")
  set "self._idle_capture" (.bool false)
  let q ← queueA
  let _ ← (if ¬q = [] then do
    let _ ← say 4 (return .str (cs "idle quit with " ++ (Bd.num q.length ++ cs " leftover responses")))
    putBack n else return .none : M V)
  let _ ← tryX endIdle ["OSError"] fun e => ifV excType (return .none) (raise e)
  return .bool false
/-- The state is again what it was, and the capture is off, before anything is sent. What nobody read is put back. An OSError at the end goes on only when the body of the with ended without an exception. The answer is False. -/
def IdlerExitAt (n : Nat) (excType : V) (w : World) (s : S) (y : R V) : Prop := Idl s "_imap" y fun _ => Got (fun z => Dbg 4 w s z (fun s => z = w.ask "self._mesg" [st "idle done"] s) fun s => z = (.ok .none, s)) y fun _ s => Idl s "_saved_state" y fun t => ∀ s1, s1 = s.put [(cs "self.state", t), (cs "self._idle_capture", .bool false)] →
  QueueA s1 y fun q => Got (fun z => (¬q = [] → Got (Say 4 (fun s x => x = (.ok (.str (cs "idle quit with " ++ (Bd.num q.length ++ cs " leftover responses"))), s)) w s1) z fun _ s => PutBack w z n s) ∧ (¬¬q = [] → z = (.ok .none, s1))) y fun _ s =>
  Got (fun z => Tried (EndIdle w s) ["OSError"] z (fun e s => IfV excType w s z (fun s => z = (.ok .none, s)) fun s => z = (.error e, s)) fun a s => z = (.ok a, s)) y fun _ s => y = (.ok (.bool false), s)
theorem idlerExit_iff {n e w s y} : IdlerExitAt n e w s y ↔ y = idlerExit n e w s := by
  unfold idlerExit imapM IdlerExitAt; simp only [bind_run, set_run, then_ok, try_run, forall_eq]
  refine idl_iff fun _ => got_iff (fun _ => dbg_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => idl_iff fun _ => queue_iff fun _ => got_iff (fun _ => ?_) fun _ _ => got_iff (fun _ => ?_) fun _ _ => Iff.rfl
  · rw [ite_run]; exact if_iff (by rw [bind_run]; exact got_iff (fun _ => say_iff fun _ _ => Iff.rfl) fun _ _ => putBack_iff _ _) Iff.rfl
  · exact tried_iff (k := fun a s => (.ok a, s)) (fun _ => endIdle_iff) (fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl
theorem exit_le (e : V) (n : Nat) : Le (idlerExit n e) (idlerExit (n + 1) e) :=
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_ite (le_bind (le_refl _) fun _ => putBack_le n) (le_refl _)) fun _ => le_refl _

/-! ### _pop (:1659-1707) and __next__ (:1709-1723) -/
/-- `v[0]`: of a text a text, of bytes a number, and of a dict the value of the key 0 -/
def firstItem (v : V) : M V := onSome (textOf v) (fun t => onSome t.head? (fun c => return .str [c]) (raise (builtinX "IndexError" ["LookupError"] (cs "string index out of range")))) <|
  onSome (rawOf v) (fun t => onSome t.head? (fun c => return .int c) (raise (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")))) <|
  onSome (pairsOf v) (fun l => do onSome (← fun _ s => (.ok (findIn s (.int 0) l), s)) (fun v => return v) (noKey (.int 0))) (itemOf v (.int 0))
def FirstItem (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => OnSome t.head? (fun c => y = (.ok (.str [c]), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s))) <|
  OnSome (rawOf v) (fun t => OnSome t.head? (fun c => y = (.ok (.int c), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")), s))) <|
  OnSome (pairsOf v) (fun l => FindIn s (.int 0) l (fun v => y = (.ok v, s)) (NoKey (.int 0) s y)) (ItemOfAt v (.int 0) w s y)
theorem firstItem_iff {v w s y} : FirstItem v w s y ↔ y = firstItem v w s := onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun l => by
    rw [bind_run, then_ok]
    refine (findIn_iff (fun _ => Iff.rfl) (noKey_iff (w := w))).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findIn s (.int 0) l <;> rfl) itemOf_iff))
/-- `imap._mesg(f'idle _pop({timeout}) ' + tail)` from debug 4 on, where a tail may have resp[0] at its end -/
def sayPop (timeout : V) (tail : String) (resp : Option V) : M V := say 4 (do
  let t ← fmt timeout
  let r ← (match resp with | some r => do fmt (← firstItem r) | none => return [] : M T)
  return .str (cs "idle _pop(" ++ (t ++ (cs ") " ++ (cs tail ++ r)))))
def SayPop (timeout : V) (tail : String) (resp : Option V) (w : World) (s : S) (y : R V) : Prop := Say 4 (fun s x => Fmt timeout w s x fun t s =>
  (∀ r, resp = some r → Got (FirstItem r w s) x fun v s => Fmt v w s x fun r s => x = (.ok (.str (cs "idle _pop(" ++ (t ++ (cs ") " ++ (cs tail ++ r))))), s)) ∧ (resp = none → x = (.ok (.str (cs "idle _pop(" ++ (t ++ (cs ") " ++ cs tail)))), s))) w s y
theorem sayPop_iff {t tail r w s y} : SayPop t tail r w s y ↔ y = sayPop t tail r w s := say_iff fun _ _ => by
  rw [bind_run]; refine fmt_iff fun _ _ => ?_
  cases r with
  | none => exact Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨fun _ e => (by cases e), fun _ => h⟩⟩ (by simp only [bind_run, pure_run, then_ok, List.append_nil])
  | some r => simp only [bind_run, then_then]; exact Iff.trans ⟨fun h => h.1 r rfl, fun h => ⟨fun _ e => (by cases e; exact h), fun e => by cases e⟩⟩ (got_iff (fun _ => firstItem_iff) fun _ _ => fmt_iff fun _ _ => Iff.rfl)
/-- `imap._idle_responses.pop(0)`; none for an empty list -/
def firstOut : M (Option V) := do match ← queueA with | [] => return none | r :: q => do set "self._idle_responses" (V.list q); return some r
def FirstOut {β : Type} (s : S) (y : R β) (No : Prop) (K : V → S → Prop) : Prop := QueueA s y fun l => (l = [] → No) ∧ ∀ r q, l = r :: q → K r (s.put [(cs "self._idle_responses", V.list q)])
theorem firstOut_iff {β : Type} {w s} {y : R β} {No : Prop} {K : V → S → Prop} {k : Option V → S → R β} (h0 : No ↔ y = k none s) (h : ∀ r s, K r s ↔ y = k (some r) s) : FirstOut s y No K ↔ y = Then (firstOut w s) k := by
  unfold firstOut; rw [bind_run, then_then]
  refine queue_iff fun l => ?_
  cases l with
  | nil => exact ⟨fun q => h0.1 (q.1 rfl), fun q => ⟨fun _ => h0.2 q, fun _ _ e => by cases e⟩⟩
  | cons r q => exact ⟨fun p => (h _ _).1 (p.2 r q rfl), fun p => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact (h _ _).2 p)⟩⟩
/-- `('', None)`, the default of `_pop` -/
def noResp : V := Dt.tupleV [st "", .none]
def readPop (timeout dflt : V) : M V := do
  match ← tryX (do let _ ← call "self._get_response" [timeout]; return none) ["_responsetimeout"] fun _ => do let _ ← sayPop timeout "done" none; return some dflt with
  | some d => return d
  | none => match ← firstOut with
    | none => raise (builtinX "IndexError" ["LookupError"] (cs "pop from empty list"))
    | some resp => do let _ ← sayPop timeout "read " (some resp); return resp
def ReadPop (timeout dflt : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "self._get_response" [timeout] s) ["_responsetimeout"] y (fun _ s => Got (SayPop timeout "done" none w s) y fun _ s => y = (.ok dflt, s))
  fun _ s => FirstOut s y (y = (.error (builtinX "IndexError" ["LookupError"] (cs "pop from empty list")), s)) fun resp s => Got (SayPop timeout "read " (some resp) w s) y fun _ s => y = (.ok resp, s)
theorem else_then {α β γ : Type} {r : R α} {c} {g : X → S → R β} {j : α → S → R β} {k : β → S → R γ} : Then (Else r c g j) k = Else r c (fun e s => Then (g e s) k) fun a s => Then (j a s) k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; dsimp only; split <;> rfl
  · rfl
theorem readPop_iff {t d w s y} : ReadPop t d w s y ↔ y = readPop t d w s := by
  unfold readPop
  have e : ∀ h : X → M (Option V), tryX (do let _ ← call "self._get_response" [t]; return none) ["_responsetimeout"] h w s = Else (w.ask "self._get_response" [t] s) ["_responsetimeout"] (fun e s => h e w s) fun _ s => (.ok none, s) := fun h => by
    rw [try_else, bind_run]; show Else (Then (w.ask _ _ s) _) _ _ _ = _
    rcases w.ask "self._get_response" [t] s with ⟨_ | _, _⟩ <;> rfl
  rw [bind_run, e, else_then]
  refine or_iff (fun _ _ => by simp only [bind_run, then_then]; exact got_iff (fun _ => sayPop_iff) fun _ _ => Iff.rfl) fun _ _ => ?_
  rw [then_ok]; dsimp only; rw [bind_run]
  exact firstOut_iff Iff.rfl fun _ _ => by dsimp only; rw [bind_run]; exact got_iff (fun _ => sayPop_iff) fun _ _ => Iff.rfl
def idlerPop (timeout dflt : V) : M V := do
  let _ ← imapM
  ifV (← neC (← im "state") (st "IDLING")) (raise (errX (cs "_pop() only works during IDLE"))) (do
    match ← firstOut with
    | some resp => do let _ ← sayPop timeout "de-queued " (some resp); return resp
    | none => do
      let _ ← sayPop timeout "reading" none
      if ¬timeout = .none then do ifV (← cmpM .le timeout (.int 0)) (return dflt) (do readPop (← call "float" [timeout]) dflt) else readPop timeout dflt)
/-- A response that waits is given at once. Else the default for a timeout that is not above 0, and without a reading; else one more response is read, with the float of the timeout. When the time is over this is the default. -/
def IdlerPopAt (timeout dflt : V) (w : World) (s : S) (y : R V) : Prop := Idl s "_imap" y fun _ => Im s "state" y fun t => Got (NeC t (st "IDLING") w s) y fun b s => IfV b w s y (fun s => y = (.error (errX (cs "_pop() only works during IDLE")), s)) fun s =>
  FirstOut s y (Got (SayPop timeout "reading" none w s) y fun _ s => (¬timeout = .none → Got (CmpAt .le timeout (.int 0) w s) y fun b s => IfV b w s y (fun s => y = (.ok dflt, s)) fun s => On (w.ask "float" [timeout] s) y fun t s => ReadPop t dflt w s y) ∧ (¬¬timeout = .none → ReadPop timeout dflt w s y))
    fun resp s => Got (SayPop timeout "de-queued " (some resp) w s) y fun _ s => y = (.ok resp, s)
theorem idlerPop_iff {t d w s y} : IdlerPopAt t d w s y ↔ y = idlerPop t d w s := by
  unfold idlerPop imapM; simp only [bind_run]
  refine idl_iff fun _ => im_iff fun _ => got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine firstOut_iff ?_ fun _ _ => by dsimp only; rw [bind_run]; exact got_iff (fun _ => sayPop_iff) fun _ _ => Iff.rfl
  dsimp only; rw [bind_run]
  refine got_iff (fun _ => sayPop_iff) fun _ _ => ?_
  rw [ite_run]; exact if_iff (by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact on_iff fun _ _ => readPop_iff) readPop_iff
/-- `a - b` -/
def subM (a b : V) : M V := if known a = true ∧ known b = true then onSome (numOf a) (fun i => onSome (numOf b) (fun j => return .int (i - j)) (raise (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'")))))))
  (raise (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'")))))) else call "-" [a, b]
def SubAt (a b : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known b = true → OnSome (numOf a) (fun i => OnSome (numOf b) (fun j => y = (.ok (.int (i - j)), s)) (y = (.error (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'"))))), s)))
  (y = (.error (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'"))))), s))) ∧ (¬(known a = true ∧ known b = true) → y = w.ask "-" [a, b] s)
theorem sub_iff {a b w s y} : SubAt a b w s y ↔ y = subM a b w s := by unfold subM; rw [ite_run]; exact if_iff (onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl
def stopX : X := builtinX "StopIteration" []
def idlerNext : M V := do
  let _ ← imapM
  let timeout ← (if (← idl "_duration") = .none then return .none else do let d ← idl "_deadline"; subM d (← call "time.monotonic") : M V)
  let (typ, data) ← unpack2 (← call "idler._pop" [timeout])
  ifV typ (return Dt.tupleV [typ, data]) (do let _ ← dbg 4 (mesg (st "idle iterator exhausted")) (return .none); raise stopX)
/-- The next response, waiting for no longer than what is left of the duration; a false type is the end. -/
def IdlerNextAt (w : World) (s : S) (y : R V) : Prop := Idl s "_imap" y fun _ => Idl s "_duration" y fun d => Got (fun z => (d = .none → z = (.ok .none, s)) ∧ (¬d = .none → Idl s "_deadline" z fun d => On (w.ask "time.monotonic" [] s) z fun now s => SubAt d now w s z)) y fun t s =>
  On (w.ask "idler._pop" [t] s) y fun r s => Unpack2 r w s y fun typ data s => IfV typ w s y (fun s => y = (.ok (Dt.tupleV [typ, data]), s)) fun s => Got (fun z => Dbg 4 w s z (fun s => z = w.ask "self._mesg" [st "idle iterator exhausted"] s) fun s => z = (.ok .none, s)) y fun _ s => y = (.error stopX, s)
theorem idlerNext_iff {w s y} : IdlerNextAt w s y ↔ y = idlerNext w s := by
  unfold idlerNext imapM; simp only [bind_run, then_then]
  refine idl_iff fun _ => idl_iff fun _ => got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact idl_iff fun _ => on_iff fun _ _ => sub_iff)) fun _ _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run]; exact got_iff (fun _ => dbg_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### burst (:1725-1745), a generator -/
/-- Where the generator stands: before its first line, at its first yield, or at the yield of the loop -/
inductive At | start | first | more
deriving DecidableEq
/-- What a turn gives: the value of a yield with the new place, or none at the end -/
abbrev Turn := Option (V × At)
/-- A StopIteration that leaves a generator becomes a RuntimeError. -/
def inGen {α : Type} (m : M α) : M α := tryX m ["StopIteration"] fun _ => raise (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))
def burstMore (interval : V) : M Turn := do let r ← call "idler._pop" [interval, .none]; ifV r (return some (r, .more)) (return none)
def burstBody (interval : V) : At → Option X → M Turn
  | .start, some e => raise e
  | .start, none => do
    let _ ← imapM
    ifV (← im "sock") (tryX (do let r ← call "next" [cls "idler"]; return some (r, .first)) ["StopIteration"] fun _ => return none) (do let _ ← imapM; raise (errX (cs "burst() requires a socket connection")))
  | .first, some e => if ["StopIteration"].any e.is = true then return none else raise e
  | .first, none => burstMore interval
  | .more, some e => raise e
  | .more, none => burstMore interval
/-- One turn from the place p: next() for thrown none, throw(e) for some e. A throw before the first line ends the generator with e itself, a StopIteration too, and the body does not run. -/
def burst (interval : V) (p : At) (thrown : Option X) : M Turn := match p, thrown with
  | .start, some e => raise e
  | p, t => inGen (burstBody interval p t)
def BurstMore (interval : V) (w : World) (s : S) (y : R Turn) : Prop := On (w.ask "idler._pop" [interval, .none] s) y fun r s => IfV r w s y (fun s => y = (.ok (some (r, .more)), s)) fun s => y = (.ok none, s)
theorem burstMore_iff {i w s y} : BurstMore i w s y ↔ y = burstMore i w s := by unfold burstMore; rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def BurstBody (interval : V) (p : At) (thrown : Option X) (w : World) (s : S) (y : R Turn) : Prop :=
  (p = .start → (∀ e, thrown = some e → y = (.error e, s)) ∧ (thrown = none → Idl s "_imap" y fun _ => Im s "sock" y fun k => IfV k w s y
    (fun s => Or (w.ask "next" [cls "idler"] s) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun r s => y = (.ok (some (r, .first)), s)) fun s => Idl s "_imap" y fun _ => y = (.error (errX (cs "burst() requires a socket connection")), s))) ∧
  (p = .first → (∀ e, thrown = some e → (["StopIteration"].any e.is = true → y = (.ok none, s)) ∧ (¬["StopIteration"].any e.is = true → y = (.error e, s))) ∧ (thrown = none → BurstMore interval w s y)) ∧
  (p = .more → (∀ e, thrown = some e → y = (.error e, s)) ∧ (thrown = none → BurstMore interval w s y))
theorem opt_or {α : Type} {o : Option α} {P : α → Prop} {Q : Prop} : ((∀ a, o = some a → P a) ∧ (o = none → Q)) ↔ (match o with | some a => P a | none => Q) := by
  cases o with
  | none => exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ e => (by cases e), fun _ => h⟩⟩
  | some a => exact ⟨fun h => h.1 a rfl, fun h => ⟨fun _ e => (by cases e; exact h), fun e => by cases e⟩⟩
theorem burstBody_iff {i p t w s y} : BurstBody i p t w s y ↔ y = burstBody i p t w s := by
  unfold BurstBody; simp only [opt_or]
  cases p <;> cases t <;> simp only [reduceCtorEq, false_implies, true_implies, and_true, true_and] <;> unfold burstBody
  · simp only [imapM, bind_run]
    refine idl_iff fun _ => im_iff fun _ => ifV_iff (fun s => ?_) fun _ => by rw [bind_run]; exact idl_iff fun _ => Iff.rfl
    rw [try_else, bind_run]
    refine (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    show _ = Else (Then (w.ask "next" [cls "idler"] s) _) _ _ _
    rcases w.ask "next" [cls "idler"] s with ⟨_ | _, _⟩ <;> rfl
  · exact Iff.rfl
  · exact burstMore_iff
  · dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  · exact burstMore_iff
  · exact Iff.rfl
/-- Each turn of the generator: what its body gives, with a RuntimeError in the place of a StopIteration; an exception that is thrown before the first line comes out as it is. -/
def BurstAt (interval : V) (p : At) (thrown : Option X) (w : World) (s : S) (y : R Turn) : Prop := (∀ e, p = .start → thrown = some e → y = (.error e, s)) ∧ ((p = .start → thrown = none) →
  Tried (BurstBody interval p thrown w s) ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun r s => y = (.ok r, s))
theorem burst_iff {i p t w s y} : BurstAt i p t w s y ↔ y = burst i p t w s := by
  have h : Tried (BurstBody i p t w s) ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun r s => y = (.ok r, s)) ↔ y = inGen (burstBody i p t) w s := by
    unfold inGen; rw [try_run]; exact tried_iff (k := fun a s => (.ok a, s)) (fun _ => burstBody_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  unfold BurstAt; rw [h]
  cases p <;> cases t <;> unfold burst
  · exact ⟨fun q => q.2 fun _ => rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ => q⟩⟩
  · exact ⟨fun q => q.1 _ rfl rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun c => (by cases c rfl)⟩⟩
  all_goals exact ⟨fun q => q.2 fun e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
