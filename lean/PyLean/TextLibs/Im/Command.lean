import PyLean.TextLibs.Im.Wire

/-! Lib/imaplib.py: how IMAP4 keeps the untagged responses, sends a command and waits for its end; in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- `if self.debug >= n: self._mesg(m)` -/
def say (n : Nat) (m : M V) : M V := dbg n (do mesg (← m)) (return .none)
def Say (n : Nat) (P : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Dbg n w s y (fun s => Got (P s) y fun t s => y = w.ask "self._mesg" [t] s) fun s => y = (.ok .none, s)
theorem say_iff {n P m w s y} (h : ∀ s x, P s x ↔ x = m w s) : Say n P w s y ↔ y = say n m w s := dbg_iff (fun _ => by rw [bind_run]; exact got_iff (h _) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- `d.get(k)` in the dict `self.n`, and the value of `self.n[k]`, which must be there -/
def atK (n : String) (k : V) : M V := do onSome (← getK n k) (fun v => return v) (noKey k)
def AtK (n : String) (k : V) (w : World) (s : S) (y : R V) : Prop := GetK n k w s y (fun v s => y = (.ok v, s)) fun s => NoKey k s y
theorem atK_iff {n k w s y} : AtK n k w s y ↔ y = atK n k w s := getK_iff (fun _ _ => Iff.rfl) fun _ => noKey_iff

/-! ### _append_untagged (:1113-1142) -/
/-- `format(v, '')`: a text is itself, another value that is known is its str; an object is asked. -/
def fmt (v : V) : M T := if known v = true then strN v else do text (← call "format" [v])
def Fmt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (known v = true → StrN v w s y K) ∧ (¬known v = true → On (w.ask "format" [v] s) y fun t s => IsText t s y (K · s))
theorem fmt_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Fmt v w s y K ↔ y = Then (fmt v w s) k := by
  unfold fmt; rw [ite_run, then_ite]
  exact if_iff (strN_iff h) (by rw [bind_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _)
def queuedText (typ dat : V) : M V := do let t ← fmt typ; let d ← reprN 9 dat; return .str (cs "idle: queue untagged " ++ (t ++ (32 :: d)))
def QueuedText (typ dat : V) (w : World) (s : S) (y : R V) : Prop := Fmt typ w s y fun t s => ReprN w y 9 dat s fun d s => y = (.ok (.str (cs "idle: queue untagged " ++ (t ++ (32 :: d)))), s)
theorem queued_iff {t d w s y} : QueuedText t d w s y ↔ y = queuedText t d w s := by unfold queuedText; simp only [bind_run]; exact fmt_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
/-- The members of the list of responses that are kept during IDLE: pairs whose second one is a list, as __init__ and this method make them -/
def queueA : M (List V) := do onSome (listOf (← im "_idle_responses")) (fun l => return l) (raise badShape)
def QueueA {β : Type} (s : S) (y : R β) (K : List V → Prop) : Prop := Im s "_idle_responses" y fun q => OnSome (listOf q) K (y = (.error badShape, s))
theorem queue_iff {β : Type} {w s} {y : R β} {K : List V → Prop} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : QueueA s y K ↔ y = Then (queueA w s) k := by
  unfold queueA; rw [bind_run, then_then]; exact im_iff fun q => onSome_then h Iff.rfl
def newEntry (typ dat : V) : M V := do let q ← queueA; set "self._idle_responses" (V.list (q ++ [Dt.tupleV [typ, V.list [dat]]])); return .none
def lastPair (q : List V) : Option (V × List V) := match q.getLast? with | some p => (match tupleOf p with | some [t, l] => (listOf l).map fun m => (t, m) | _ => none) | none => none
/-- q ends with the pair of t and the list of the members m. -/
def LastPair (q : List V) (t : V) (m : List V) : Prop := ∃ a l, q = a ++ [Dt.tupleV [t, l]] ∧ listOf l = some m
theorem lastPair_iff {q t m} : LastPair q t m ↔ lastPair q = some (t, m) := by
  constructor
  · rintro ⟨a, l, rfl, h⟩
    have : tupleOf (Dt.tupleV [t, l]) = some [t, l] := tupleOf_iff.2 rfl
    simp only [lastPair, List.getLast?_append, List.getLast?_singleton, Option.some_or, this, h, Option.map_some]
  · intro h; unfold lastPair at h
    split at h
    · rename_i p e
      split at h
      · rename_i t' l e2
        cases hl : listOf l with
        | none => rw [hl] at h; cases h
        | some m' => rw [hl] at h; cases h; obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 e; exact ⟨a, l, by rw [tupleOf_iff.1 e2], hl⟩
      · cases h
    · cases h
def isBytes (v : V) : Bool := decide (kindOf v = cs "bytes")
def goOn (q : List V) (t : V) (m : List V) (typ dat : V) : M V := do
  ifV (← cmpM .eq t typ) (do set "self._idle_responses" (V.list (q.dropLast ++ [Dt.tupleV [t, V.list (m ++ [dat])]])); return .none) (raise (builtinX "AssertionError" []))
def GoOn (q : List V) (t : V) (m : List V) (typ dat : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq t typ w s) y fun r s => IfV r w s y (fun s => y = (.ok .none, s.put [(cs "self._idle_responses", V.list (q.dropLast ++ [Dt.tupleV [t, V.list (m ++ [dat])]]))])) fun s => y = (.error (builtinX "AssertionError" []), s)
theorem goOn_iff {q t m typ d w s y} : GoOn q t m typ d w s y ↔ y = goOn q t m typ d w s := by unfold goOn; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def queueUp (typ dat : V) : M V := do
  let q ← queueA
  if q = [] then newEntry typ dat else onSome (lastPair q) (fun p => onSome p.2.getLast? (fun x => isA (isBytes x) x (cls "bytes") (newEntry typ dat) (goOn q p.1 p.2 typ dat)) (raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")))) (raise badShape)
def NewEntry (typ dat : V) (s : S) (y : R V) : Prop := QueueA s y fun q => y = (.ok .none, s.put [(cs "self._idle_responses", V.list (q ++ [Dt.tupleV [typ, V.list [dat]]]))])
theorem newEntry_iff {t d w s y} : NewEntry t d s y ↔ y = newEntry t d w s := by unfold newEntry; rw [bind_run]; exact queue_iff fun _ => Iff.rfl
/-- With no response yet, or with bytes as the last piece of the last one, a new response begins with the one piece dat; else dat is one more piece of the last response, whose type must be the same. -/
def QueueUp (typ dat : V) (w : World) (s : S) (y : R V) : Prop := QueueA s y fun q => (q = [] → NewEntry typ dat s y) ∧ (¬q = [] →
  OnSome (lastPair q) (fun p => OnSome p.2.getLast? (fun x => IsA (isBytes x) x (cls "bytes") w s y (fun s => NewEntry typ dat s y) fun s => GoOn q p.1 p.2 typ dat w s y) (y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) (y = (.error badShape, s)))
theorem queueUp_iff {t d w s y} : QueueUp t d w s y ↔ y = queueUp t d w s := by
  unfold queueUp; rw [bind_run]
  exact queue_iff fun q => by rw [ite_run]; exact if_iff newEntry_iff (onSome_iff (fun _ => onSome_iff (fun _ => isA_iff (fun _ => newEntry_iff) fun _ => goOn_iff) Iff.rfl) Iff.rfl)
/-- `'untagged_responses[%s] %s += ["%r"]' % (typ, len(ur.get(typ, '')), dat)`; the compiler makes an f-string of this, so that each value is written before the next one is looked up. -/
def appendText (typ dat : V) : M V := do
  let t ← strN typ
  let v ← (do onSome (← getK "untagged_responses" typ) (fun v => return v) (return st "") : M V)
  let n ← strN (← lenM v)
  let d ← reprN 9 dat
  return .str (cs "untagged_responses[" ++ (t ++ (cs "] " ++ (n ++ (cs " += [\"" ++ (d ++ cs "\"]"))))))
def AppendText (typ dat : V) (w : World) (s : S) (y : R V) : Prop := StrN typ w s y fun t s => Got (fun z => GetK "untagged_responses" typ w s z (fun v s => z = (.ok v, s)) fun s => z = (.ok (st ""), s)) y fun v s => Got (LenAt v w s) y fun n s =>
  StrN n w s y fun n s => ReprN w y 9 dat s fun d s => y = (.ok (.str (cs "untagged_responses[" ++ (t ++ (cs "] " ++ (n ++ (cs " += [\"" ++ (d ++ cs "\"]"))))))), s)
theorem appendText_iff {t d w s y} : AppendText t d w s y ↔ y = appendText t d w s := by
  unfold appendText; simp only [bind_run]
  refine strN_iff fun _ _ => got_iff (fun _ => ?_) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => strN_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
  exact (getK_iff (p := fun v => return v) (q := return st "") (fun _ _ => Iff.rfl) fun _ => Iff.rfl).trans (by simp only [bind_run])
/-- The value of the key k, which is there, is another one now; the key is not hashed. -/
def putNow (n : String) (k v : V) : M V := do let l ← pairsA n; fun _ s => (.ok .none, s.put [(cs ("self." ++ n), dictV (store (keyText s) k v l))])
def PutNow (n : String) (k v : V) (s : S) (y : R V) : Prop := PairsA n s y fun l => ∀ r, StoreAt (keyText s) l k v r → y = (.ok .none, s.put [(cs ("self." ++ n), dictV r)])
theorem putNow_iff {n k v w s y} : PutNow n k v s y ↔ y = putNow n k v w s := by unfold putNow; rw [bind_run]; exact pairsA_iff fun _ => all_store
def addTo (typ dat : V) : M V := do
  onSome (← getK "untagged_responses" typ) (fun _ => do let v ← atK "untagged_responses" typ; onSome (listOf v) (fun l => putNow "untagged_responses" typ (V.list (l ++ [dat]))) (do let _ ← method "append" v [dat]; return .none)) (putK "untagged_responses" typ (V.list [dat]))
/-- dat comes last in the list of the key typ, or a new list of the one member dat becomes the value of a new key. -/
def AddTo (typ dat : V) (w : World) (s : S) (y : R V) : Prop := GetK "untagged_responses" typ w s y (fun _ s => Got (AtK "untagged_responses" typ w s) y fun v s => OnSome (listOf v) (fun l => PutNow "untagged_responses" typ (V.list (l ++ [dat])) s y) (Got (Method "append" v [dat] [] w s) y fun _ s => y = (.ok .none, s)))
  fun s => PutK "untagged_responses" typ (V.list [dat]) w s y
theorem addTo_iff {t d w s y} : AddTo t d w s y ↔ y = addTo t d w s := getK_iff (fun _ _ => by rw [bind_run]; exact got_iff (fun _ => atK_iff) fun _ _ => onSome_iff (fun _ => putNow_iff) (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl)) fun _ => putK_iff
def noneToEmpty (dat : V) : V := if dat = .none then bytesV [] else dat
def appendUntagged (typ dat : V) : M V := do
  ifV (← im "_idle_capture") (do let _ ← queueUp typ (noneToEmpty dat); let _ ← say 5 (queuedText typ (noneToEmpty dat)); return .none) (do let _ ← im "untagged_responses"; let _ ← say 5 (appendText typ (noneToEmpty dat)); addTo typ (noneToEmpty dat))
/-- None stands for empty bytes. During IDLE the response goes to the queue, and then debug tells it; else debug tells it and it goes to the dict. -/
def AppendAt (typ dat : V) (w : World) (s : S) (y : R V) : Prop := ∀ d, (dat = .none → d = bytesV []) → (¬dat = .none → d = dat) → Im s "_idle_capture" y fun c => IfV c w s y
  (fun s => Got (QueueUp typ d w s) y fun _ s => Got (Say 5 (fun s x => QueuedText typ d w s x) w s) y fun _ s => y = (.ok .none, s)) fun s => Im s "untagged_responses" y fun _ => Got (Say 5 (fun s x => AppendText typ d w s x) w s) y fun _ s => AddTo typ d w s y
theorem append_iff {t d w s y} : AppendAt t d w s y ↔ y = appendUntagged t d w s := by
  have h : AppendAt t d w s y ↔ (Im s "_idle_capture" y fun c => IfV c w s y (fun s => Got (QueueUp t (noneToEmpty d) w s) y fun _ s => Got (Say 5 (fun s x => QueuedText t (noneToEmpty d) w s x) w s) y fun _ s => y = (.ok .none, s))
      fun s => Im s "untagged_responses" y fun _ => Got (Say 5 (fun s x => AppendText t (noneToEmpty d) w s x) w s) y fun _ s => AddTo t (noneToEmpty d) w s y) := by
    unfold noneToEmpty
    by_cases e : d = .none
    · simp only [if_pos e]; exact ⟨fun l => l _ (fun _ => rfl) (fun n => absurd e n), fun l _ h _ => by rw [h e]; exact l⟩
    · simp only [if_neg e]; exact ⟨fun l => l _ (fun n => absurd n e) (fun _ => rfl), fun l _ _ h => by rw [h e]; exact l⟩
  rw [h]; unfold appendUntagged; rw [bind_run]
  exact im_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => queueUp_iff) fun _ _ => got_iff (fun _ => say_iff fun _ _ => queued_iff) fun _ _ => Iff.rfl)
    fun _ => by simp only [bind_run]; exact im_iff fun _ => got_iff (fun _ => say_iff fun _ _ => appendText_iff) fun _ _ => addTo_iff

/-! ### _check_bye (:1145-1148) -/
/-- `v.decode(self._encoding, 'replace')`, which has to give a text: v without the method is an error before the encoding is looked up. -/
def lastText (v : V) : M T := do if known v = true ∧ rawOf v = none then raise (attrX v "decode") else do let e ← im "_encoding"; text (← decodeR v e)
def LastText {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (known v = true ∧ rawOf v = none → y = (.error (attrX v "decode"), s)) ∧ (¬(known v = true ∧ rawOf v = none) → Im s "_encoding" y fun e => Got (DecodeR v e w s) y fun t s => IsText t s y (K · s))
theorem lastText_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : LastText v w s y K ↔ y = Then (lastText v w s) k := by
  unfold lastText; rw [ite_run, then_ite]
  exact if_iff Iff.rfl (by simp only [bind_run, then_then]; exact im_iff fun _ => got_iff (fun _ => decodeR_iff) fun _ _ => isText_iff fun _ => h _ _)
/-- `v[-1]`: of a text a text, of bytes a number, and of a dict the value of the key -1 -/
def lastItem (v : V) : M V := onSome (textOf v) (fun t => onSome t.getLast? (fun c => return .str [c]) (raise (builtinX "IndexError" ["LookupError"] (cs "string index out of range")))) <|
  onSome (rawOf v) (fun t => onSome t.getLast? (fun c => return .int c) (raise (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")))) <|
  onSome (pairsOf v) (fun l => do onSome (← fun _ s => (.ok (findIn s (.int (-1)) l), s)) (fun v => return v) (noKey (.int (-1)))) (itemOf v (.int (-1)))
def LastItem (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => OnSome t.getLast? (fun c => y = (.ok (.str [c]), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s))) <|
  OnSome (rawOf v) (fun t => OnSome t.getLast? (fun c => y = (.ok (.int c), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")), s))) <|
  OnSome (pairsOf v) (fun l => FindIn s (.int (-1)) l (fun v => y = (.ok v, s)) (NoKey (.int (-1)) s y)) (ItemOfAt v (.int (-1)) w s y)
theorem lastItem_iff {v w s y} : LastItem v w s y ↔ y = lastItem v w s := onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun l => by
    rw [bind_run, then_ok]
    refine (findIn_iff (fun _ => Iff.rfl) (noKey_iff (w := w))).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findIn s (.int (-1)) l <;> rfl) itemOf_iff))
def checkBye : M V := do
  onSome (← getK "untagged_responses" (st "BYE")) (fun bye => ifV bye (do let t ← lastText (← lastItem bye); raise (abortX t)) (return .none)) (return .none)
/-- A BYE with at least one member: abort with the text of the last one; else nothing. -/
def CheckByeAt (w : World) (s : S) (y : R V) : Prop := GetK "untagged_responses" (st "BYE") w s y (fun bye s => IfV bye w s y (fun s => Got (LastItem bye w s) y fun v s => LastText v w s y fun t s => y = (.error (abortX t), s)) fun s => y = (.ok .none, s))
  fun s => y = (.ok .none, s)
theorem checkBye_iff {w s y} : CheckByeAt w s y ↔ y = checkBye w s := getK_iff (fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => lastItem_iff) fun _ _ => lastText_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### _command (:1151-1231) -/
/-- `Commands[name]`; the module's dict can be given more keys, as xatom does. -/
def statesOf (name : V) : M V := do
  let _ ← hashAs "dict key" name
  onSome (← fun _ s => (.ok ((s.attrs (cs "Commands")).bind pairsOf), s)) (fun l => do onSome (← fun _ s => (.ok (findIn s name l), s)) (fun v => return v) (noKey name)) (raise badShape)
def StatesOf (name : V) (w : World) (s : S) (y : R V) : Prop := Got (HashAs "dict key" name w s) y fun _ s => OnSome ((s.attrs (cs "Commands")).bind pairsOf) (fun l => FindIn s name l (fun v => y = (.ok v, s)) (NoKey name s y)) (y = (.error badShape, s))
theorem statesOf_iff {n w s y} : StatesOf n w s y ↔ y = statesOf n w s := by
  unfold statesOf; rw [bind_run]
  refine got_iff (fun _ => hashAs_iff) fun _ s => ?_
  rw [bind_run, then_ok]
  refine onSome_iff (fun l => ?_) Iff.rfl
  rw [bind_run, then_ok]
  refine (findIn_iff (fun _ => Iff.rfl) (noKey_iff (w := w))).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findIn s n l <;> rfl
/-- `', '.join(v)` for a tuple or a list of texts, which is what Commands has -/
def joinAll (v : V) : M T := match (seqOf v).bind fun l => l.mapM textOf with | some l => return commas l | none => raise badShape
def JoinAll {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := OnSome ((seqOf v).bind fun l => l.mapM textOf) (fun l => K (commas l)) (y = (.error badShape, s))
theorem joinAll_iff {β : Type} {v w s} {y : R β} {K : T → Prop} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : JoinAll v s y K ↔ y = Then (joinAll v w s) k := by
  unfold JoinAll joinAll
  cases (seqOf v).bind fun l => l.mapM textOf with
  | some l => exact ⟨fun q => (h _).1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact (h _).2 q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- self.literal is given up; the name, the state and the states that Commands has are written in this order. -/
def illegal (name : V) : M V := do
  set "self.literal" .none
  let n ← strN name
  let t ← strN (← im "state")
  let all ← joinAll (← statesOf name)
  raise (errX (cs "command " ++ (n ++ (cs " illegal in state " ++ (t ++ (cs ", only allowed in states " ++ all))))))
def Illegal (name : V) (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = s.put [(cs "self.literal", .none)] → StrN name w s1 y fun n s => Im s "state" y fun state => StrN state w s y fun t s => Got (StatesOf name w s) y fun all s => JoinAll all s y fun all =>
  y = (.error (errX (cs "command " ++ (n ++ (cs " illegal in state " ++ (t ++ (cs ", only allowed in states " ++ all)))))), s)
theorem illegal_iff {n w s y} : Illegal n w s y ↔ y = illegal n w s := by
  unfold illegal Illegal; simp only [bind_run, forall_eq]; rw [set_run, then_ok]
  exact strN_iff fun _ _ => im_iff fun _ => strN_iff fun _ _ => got_iff (fun _ => statesOf_iff) fun _ _ => joinAll_iff fun _ => Iff.rfl
/-- What was told for the last command is forgotten. -/
def forget : List String → M V | [] => return .none | k :: l => do let _ ← (do onSome (← getK "untagged_responses" (st k)) (fun _ => delK "untagged_responses" (st k)) (return .none) : M V); forget l
def Forget (w : World) (y : R V) : List String → S → Prop | [], s => y = (.ok .none, s) | k :: l, s => Got (fun z => GetK "untagged_responses" (st k) w s z (fun _ s => DelK "untagged_responses" (st k) w s z) fun s => z = (.ok .none, s)) y fun _ s => Forget w y l s
theorem forget_iff {w y} : ∀ l s, Forget w y l s ↔ y = forget l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold Forget forget; rw [bind_run]; exact got_iff (fun _ => getK_iff (fun _ _ => delK_iff) fun _ => Iff.rfl) fun _ s => forget_iff l s
/-- The arguments behind the name: None is left out, a text becomes bytes; NUL, CR or LF is an error. -/
def addArgs : List V → V → M V
  | [], data => return data
  | a :: l, data => if a = .none then addArgs l data else do
    let a ← asBytes a
    let t ← octets a
    if 0 ∈ t ∨ 13 ∈ t ∨ 10 ∈ t then raise (builtinX "ValueError" [] (cs "NUL, CR and LF not allowed in commands")) else do addArgs l (← addM (← addM data (bytesV [32])) a)
def AddArgs (w : World) (y : R V) : List V → V → S → Prop
  | [], data, s => y = (.ok data, s)
  | a :: l, data, s => (a = .none → AddArgs w y l data s) ∧ (¬a = .none → Got (AsBytes a w s) y fun a s => Octets a w s y fun t s =>
    (0 ∈ t ∨ 13 ∈ t ∨ 10 ∈ t → y = (.error (builtinX "ValueError" [] (cs "NUL, CR and LF not allowed in commands")), s)) ∧
    (¬(0 ∈ t ∨ 13 ∈ t ∨ 10 ∈ t) → Got (AddAt data (bytesV [32]) w s) y fun d s => Got (AddAt d a w s) y fun d s => AddArgs w y l d s))
theorem addArgs_iff {w y} : ∀ l d s, AddArgs w y l d s ↔ y = addArgs l d w s
  | [], _, _ => Iff.rfl
  | a :: l, d, s => by
    unfold AddArgs addArgs; rw [ite_run]
    refine if_iff (addArgs_iff l _ _) ?_
    simp only [bind_run]
    exact got_iff (fun _ => asBytes_iff) fun _ _ => octets_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => addArgs_iff l _ _)
/-- `type(literal) is type(self._command)`: a name stands for a bound method. -/
def isBound (v : V) : Bool := match v with | .meth _ => true | _ => false
/-- The size of the literal in braces, and with utf8_enabled `UTF8 (~` before it and a parenthesis behind the literal -/
def sized (data literal : V) : M (V × V) := do
  ifV (← im "utf8_enabled") (do
    let n ← strN (← lenM literal)
    let d ← addM data (← bytesIn (.str (cs " UTF8 (~{" ++ (n ++ cs "}"))) (← im "_encoding"))
    return (d, ← addM literal (bytesV [41]))) (do
    let n ← strN (← lenM literal)
    return (← addM data (← bytesIn (.str (cs " {" ++ (n ++ cs "}"))) (← im "_encoding")), literal))
def Sized (data literal : V) (w : World) (s : S) (y : R (V × V)) : Prop := Im s "utf8_enabled" y fun u => IfV u w s y
  (fun s => Got (LenAt literal w s) y fun n s => StrN n w s y fun n s => Im s "_encoding" y fun e => Got (BytesIn (.str (cs " UTF8 (~{" ++ (n ++ cs "}"))) e w s) y fun b s => Got (AddAt data b w s) y fun d s => Got (AddAt literal (bytesV [41]) w s) y fun l s => y = (.ok (d, l), s))
  fun s => Got (LenAt literal w s) y fun n s => StrN n w s y fun n s => Im s "_encoding" y fun e => Got (BytesIn (.str (cs " {" ++ (n ++ cs "}"))) e w s) y fun b s => Got (AddAt data b w s) y fun d s => y = (.ok (d, literal), s)
theorem sized_iff {d l w s y} : Sized d l w s y ↔ y = sized d l w s := by
  unfold sized; rw [bind_run]
  refine im_iff fun _ => ifV_iff (fun _ => ?_) fun _ => ?_ <;> simp only [bind_run]
  · exact got_iff (fun _ => len_iff) fun _ _ => strN_iff fun _ _ => im_iff fun _ => got_iff (fun _ => bytesIn_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => Iff.rfl
  · exact got_iff (fun _ => len_iff) fun _ _ => strN_iff fun _ _ => im_iff fun _ => got_iff (fun _ => bytesIn_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => Iff.rfl
/-- An OSError of m becomes an abort with its text. -/
def sending (m : M V) : M V := tryX m ["OSError"] fun e => do let t ← strE e; raise (abortX (cs "socket error: " ++ t))
def Sending (P : R V → Prop) (w : World) (y : R V) : Prop := Tried P ["OSError"] y (fun e s => StrE e w s y fun t s => y = (.error (abortX (cs "socket error: " ++ t)), s)) fun a s => y = (.ok a, s)
theorem sending_iff {P m w s y} (h : ∀ x, P x ↔ x = m w s) : Sending P w y ↔ y = sending m w s := by
  unfold sending; rw [try_run]; exact tried_iff h (fun _ _ => by rw [bind_run]; exact strE_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `while self._get_response(): if self.tagged_commands[tag]: return tag`; true when the command has ended -/
def goAhead (tag : V) : Nat → M Bool
  | 0 => raise fuelX
  | n + 1 => do ifV (← call "self._get_response") (do ifV (← atK "tagged_commands" tag) (return true) (goAhead tag n)) (return false)
def GoAhead (tag : V) (w : World) (y : R Bool) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => On (w.ask "self._get_response" [] s) y fun r s => IfV r w s y (fun s => Got (AtK "tagged_commands" tag w s) y fun v s => IfV v w s y (fun s => y = (.ok true, s)) fun s => GoAhead tag w y n s) fun s => y = (.ok false, s)
theorem goAhead_iff {t w y} : ∀ n s, GoAhead t w y n s ↔ y = goAhead t n w s
  | 0, _ => Iff.rfl
  | n + 1, _ => by unfold GoAhead goAhead; rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => atK_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => goAhead_iff n _) fun _ => Iff.rfl
def twoSends (l : V) : M V := do let _ ← call "self.send" [l]; call "self.send" [bytesV [13, 10]]
/-- One literal for each continuation response; the bound method f makes the next one from that response, until the command has ended; without f there is one literal. -/
def literals (tag : V) (f : Option V) (literal : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    if (← goAhead tag n) = true then return tag else do
      let l ← onSome f (fun f => do applyV f [← im "continuation_response"]) (return literal)
      let _ ← say 4 (do leadS "write literal size " (← lenM l))
      let _ ← sending (twoSends l)
      onSome f (fun _ => literals tag f literal n) (return tag)
def Literals (tag : V) (f : Option V) (literal : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (fun z => GoAhead tag w z n s) y fun b s => (b = true → y = (.ok tag, s)) ∧ (¬b = true →
    Got (fun z => OnSome f (fun f => Im s "continuation_response" z fun r => ApplyAt f [r] w s z) (z = (.ok literal, s))) y fun l s =>
    Got (Say 4 (fun s x => Got (LenAt l w s) x fun n s => LeadS "write literal size " n w s x) w s) y fun _ s =>
    Got (Sending (fun z => On (w.ask "self.send" [l] s) z fun _ s => z = w.ask "self.send" [bytesV [13, 10]] s) w) y fun _ s => OnSome f (fun _ => Literals tag f literal w y n s) (y = (.ok tag, s)))
theorem literals_iff {t f l w y} : ∀ n s, Literals t f l w y n s ↔ y = literals t f l n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold Literals literals; rw [bind_run]
    refine got_iff (fun _ => goAhead_iff n s) fun _ _ => ?_
    rw [ite_run]; refine if_iff Iff.rfl ?_
    simp only [bind_run]
    refine got_iff (fun _ => ?_) fun _ _ => got_iff (fun _ => say_iff fun _ _ => ?_) fun _ _ => got_iff (fun _ => sending_iff fun _ => ?_) fun _ _ => ?_
    · exact onSome_iff (fun _ => by rw [bind_run]; exact im_iff fun _ => apply_iff) Iff.rfl
    · rw [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => leadS_iff
    · unfold twoSends; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
    · exact onSome_iff (fun _ => literals_iff n _) Iff.rfl
def takeLiteral (data literal : V) : M (V × V) := do
  if literal = .none then return (data, literal) else do set "self.literal" .none; if isBound literal = true then return (data, literal) else sized data literal
def TakeLiteral (data literal : V) (w : World) (s : S) (y : R (V × V)) : Prop := (literal = .none → y = (.ok (data, literal), s)) ∧ (¬literal = .none → ∀ s1, s1 = s.put [(cs "self.literal", .none)] →
  (isBound literal = true → y = (.ok (data, literal), s1)) ∧ (¬isBound literal = true → Sized data literal w s1 y))
theorem takeLiteral_iff {d l w s y} : TakeLiteral d l w s y ↔ y = takeLiteral d l w s := by
  unfold takeLiteral TakeLiteral; rw [ite_run]
  refine if_iff Iff.rfl ?_
  rw [bind_run, set_run, then_ok, ite_run]; simp only [forall_eq]; exact if_iff Iff.rfl sized_iff
/-- The line with CR and LF is sent, and then the literal, when there is one; the answer is the tag. -/
def sendAll (n : Nat) (tag data : V) : M V := do
  let literal ← im "literal"
  let p ← takeLiteral data literal
  let _ ← noted "> " p.1
  let _ ← sending (do call "self.send" [← addM p.1 (bytesV [13, 10])])
  if p.2 = .none then return tag else literals tag (if isBound literal = true then some literal else none) p.2 n
def SendAll (n : Nat) (tag data : V) (w : World) (s : S) (y : R V) : Prop := Im s "literal" y fun literal => Got (TakeLiteral data literal w s) y fun p s => Got (Noted "> " p.1 w s) y fun _ s =>
  Got (Sending (fun z => Got (AddAt p.1 (bytesV [13, 10]) w s) z fun d s => z = w.ask "self.send" [d] s) w) y fun _ s => (p.2 = .none → y = (.ok tag, s)) ∧ (¬p.2 = .none →
  (isBound literal = true → Literals tag (some literal) p.2 w y n s) ∧ (¬isBound literal = true → Literals tag none p.2 w y n s))
theorem sendAll_iff {n t d w s y} : SendAll n t d w s y ↔ y = sendAll n t d w s := by
  unfold sendAll; simp only [bind_run]
  refine im_iff fun l => got_iff (fun _ => takeLiteral_iff) fun p s => got_iff (fun _ => noted_iff) fun _ _ => got_iff (fun _ => sending_iff fun _ => by rw [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => Iff.rfl) fun _ _ => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  by_cases h : isBound l = true <;> simp only [h, not_true, not_false_eq_true, true_implies, false_implies, and_true, true_and, if_true, if_false, Bool.false_eq_true] <;> exact literals_iff _ _
def commandGo (n : Nat) (name : V) (args : List V) : M V := do
  let tag ← call "self._new_tag"
  let b ← bytesIn name (← im "_encoding")
  let data ← addArgs args (← addM (← addM tag (bytesV [32])) b)
  sendAll n tag data
def CommandGo (n : Nat) (name : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._new_tag" [] s) y fun tag s => Im s "_encoding" y fun e => Got (BytesIn name e w s) y fun b s =>
  Got (AddAt tag (bytesV [32]) w s) y fun d s => Got (AddAt d b w s) y fun d s => Got (fun z => AddArgs w z args d s) y fun d s => SendAll n tag d w s y
theorem commandGo_iff {n name args w s y} : CommandGo n name args w s y ↔ y = commandGo n name args w s := by
  unfold commandGo; simp only [bind_run]
  exact on_iff fun _ _ => im_iff fun _ => got_iff (fun _ => bytesIn_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => addArgs_iff _ _ _) fun _ _ => sendAll_iff
def command (n : Nat) (name : V) (args : List V) : M V := do
  let state ← im "state"
  let all ← statesOf name
  ifV (← Xs.inM state all) (do
    let _ ← forget ["OK", "NO", "BAD"]
    onSome (← getK "untagged_responses" (st "READ-ONLY")) (fun _ => do ifV (← im "is_readonly") (commandGo n name args) (raise (readonlyX (cs "mailbox status changed to READ-ONLY")))) (commandGo n name args)) (illegal name)
/-- n bounds the turns of the loops. A command that the state does not allow is an error; a mailbox that has become read-only is one too; else the line is sent under a new tag. -/
def CommandAt (n : Nat) (name : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := Im s "state" y fun state => Got (StatesOf name w s) y fun all s => Got (Xs.InAt state all w s) y fun r s => IfV r w s y
  (fun s => Got (fun z => Forget w z ["OK", "NO", "BAD"] s) y fun _ s => GetK "untagged_responses" (st "READ-ONLY") w s y
    (fun _ s => Im s "is_readonly" y fun r => IfV r w s y (fun s => CommandGo n name args w s y) fun s => y = (.error (readonlyX (cs "mailbox status changed to READ-ONLY")), s)) fun s => CommandGo n name args w s y)
  fun s => Illegal name w s y
theorem command_iff {n name args w s y} : CommandAt n name args w s y ↔ y = command n name args w s := by
  unfold command; simp only [bind_run]
  refine im_iff fun _ => got_iff (fun _ => statesOf_iff) fun _ _ => got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => illegal_iff
  rw [bind_run]
  exact got_iff (fun _ => forget_iff _ _) fun _ _ => getK_iff (fun _ _ => by rw [bind_run]; exact im_iff fun _ => ifV_iff (fun _ => commandGo_iff) fun _ => Iff.rfl) fun _ => commandGo_iff
theorem le_onSome {α β : Type} {o : Option α} {p p' : α → M β} {q q' : M β} (h1 : ∀ a, Le (p a) (p' a)) (h2 : Le q q') : Le (onSome o p q) (onSome o p' q') := by cases o; exact h2; exact h1 _
theorem goAhead_le (t : V) : ∀ n, Le (goAhead t n) (goAhead t (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_ifV (le_refl _) (goAhead_le t n)) (le_refl _)
theorem literals_le (t f l) : ∀ n, Le (literals t f l n) (literals t f l (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (goAhead_le t n) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_onSome (fun _ => literals_le t f l n) (le_refl _))
theorem command_settled (name args) : Settled fun n => command n name args := settled fun n => by
  have go : Le (commandGo n name args) (commandGo (n + 1) name args) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (literals_le _ _ _ n)
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_ifV go (le_refl _)) go) (le_refl _)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
