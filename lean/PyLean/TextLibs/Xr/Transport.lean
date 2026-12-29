import PyLean.TextLibs.Xr.Multi

/-! Lib/xmlrpc/client.py: Transport and SafeTransport (:1104-1354), with the laws, in the frame of Pdb/Out.lean. The connection and the response are objects of the outside: each call of a method of them, and each attribute that is read, is a call with its arguments and its answer. A method of self that a subclass may have in another form is such a call too. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### `a, b = v` (Python/ceval.c:2340-2445) -/
def tooFew (n i : Nat) : X := builtinX "ValueError" [] (cs s!"not enough values to unpack (expected {n}, got {i})")
def tooMany (n : Nat) : X := builtinX "ValueError" [] (cs s!"too many values to unpack (expected {n})")
def tooManyOf (n i : Nat) : X := builtinX "ValueError" [] (cs s!"too many values to unpack (expected {n}, got {i})")
def noUnpack (v : V) : X := typeX (cs "cannot unpack non-iterable " ++ (kindOf v ++ cs " object"))
/-- k more values are taken from the iterator it, and then one more, which must not be there. -/
def takeN (it : V) (n : Nat) : Nat → List V → M (List V)
  | 0, a => fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.ok a, s)) fun _ s => (.error (tooMany n), s)
  | k + 1, a => fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.error (tooFew n a.length), s)) fun x s => takeN it n k (a ++ [x]) w s
def TakeN (it : V) (n : Nat) (w : World) (y : R (List V)) : Nat → List V → S → Prop
  | 0, a, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.ok a, s)) fun _ s => y = (.error (tooMany n), s)
  | k + 1, a, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.error (tooFew n a.length), s)) fun x s => TakeN it n w y k (a ++ [x]) s
theorem takeN_iff {it n w y} : ∀ k a s, TakeN it n w y k a s ↔ y = takeN it n k a w s
  | 0, _, _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  | k + 1, _, _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => takeN_iff k _ _
/-- The values of v, which must be n. The length of a tuple, a list and a dict is in the text for too many of them. -/
def unpack (n : Nat) (v : V) : M (List V) := match seqOf v with
  | some l => if l.length = n then return l else if l.length < n then raise (tooFew n l.length) else if ((listOf v).isSome || (tupleOf v).isSome || isDict v) = true then raise (tooManyOf n l.length) else raise (tooMany n)
  | none => if known v = true then raise (noUnpack v) else do takeN (← call "iter" [v]) n n []
def UnpackAt (n : Nat) (v : V) (w : World) (s : S) (y : R (List V)) : Prop :=
  (∀ l, seqOf v = some l → (l.length = n → y = (.ok l, s)) ∧ (¬l.length = n → (l.length < n → y = (.error (tooFew n l.length), s)) ∧ (¬l.length < n →
    (((listOf v).isSome || (tupleOf v).isSome || isDict v) = true → y = (.error (tooManyOf n l.length), s)) ∧ (¬((listOf v).isSome || (tupleOf v).isSome || isDict v) = true → y = (.error (tooMany n), s))))) ∧
  (seqOf v = none → (known v = true → y = (.error (noUnpack v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => TakeN it n w y n [] s))
theorem unpack_iff {n v w s y} : UnpackAt n v w s y ↔ y = unpack n v w s := by
  refine (optR_iff (p := fun l => (if l.length = n then return l else if l.length < n then raise (tooFew n l.length) else if ((listOf v).isSome || (tupleOf v).isSome || isDict v) = true then raise (tooManyOf n l.length) else raise (tooMany n) : M (List V)) w s)
    (q := (if known v = true then raise (noUnpack v) else do takeN (← call "iter" [v]) n n [] : M (List V)) w s) (fun l => ?_) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
  · simp only [ite_run, bind_run]; exact if_iff Iff.rfl (on_iff fun _ _ => takeN_iff _ _ _)
  · unfold unpack; cases seqOf v <;> rfl
def unpack2 (v : V) : M (V × V) := do match ← unpack 2 v with | [a, b] => return (a, b) | _ => raise badShape
def unpack3 (v : V) : M (V × V × V) := do match ← unpack 3 v with | [a, b, c] => return (a, b, c) | _ => raise badShape
/-- `a, b = v`, and K holds of the two -/
def Unpack2 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := Got (UnpackAt 2 v w s) y fun l s => (∀ a b, l = [a, b] → K a b s) ∧ ((∀ a b, l ≠ [a, b]) → y = (.error badShape, s))
def Unpack3 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → V → S → Prop) : Prop := Got (UnpackAt 3 v w s) y fun l s => (∀ a b c, l = [a, b, c] → K a b c s) ∧ ((∀ a b c, l ≠ [a, b, c]) → y = (.error badShape, s))
theorem unpack2_iff {β : Type} {v w s} {y : R β} {K : V → V → S → Prop} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : Unpack2 v w s y K ↔ y = Then (unpack2 v w s) k := by
  unfold unpack2; rw [bind_run, then_then]
  refine got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  case cons.cons.nil => exact ⟨fun q => (h a b s).1 (q.1 a b rfl), fun q => ⟨fun _ _ e => (by cases e; exact (h a b s).2 q), fun n => absurd rfl (n a b)⟩⟩
  all_goals exact ⟨fun q => q.2 fun _ _ e => (by cases e), fun q => ⟨fun _ _ e => (by cases e), fun _ => q⟩⟩
theorem unpack3_iff {β : Type} {v w s} {y : R β} {K : V → V → V → S → Prop} {k : V × V × V → S → R β} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : Unpack3 v w s y K ↔ y = Then (unpack3 v w s) k := by
  unfold unpack3; rw [bind_run, then_then]
  refine got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  case cons.cons.cons.nil => exact ⟨fun q => (h a b c s).1 (q.1 a b c rfl), fun q => ⟨fun _ _ _ e => (by cases e; exact (h a b c s).2 q), fun n => absurd rfl (n a b c)⟩⟩
  all_goals exact ⟨fun q => q.2 fun _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q⟩⟩

/-! ### `a + b`, `len(v)`, `list(v)`, `dict(v)` and append -/
def noAdd (a b : V) : X := match kindOf a with
  | k => if k = cs "str" ∨ k = cs "list" ∨ k = cs "tuple" then typeX (cs "can only concatenate " ++ (k ++ (cs " (not \"" ++ (kindOf b ++ (cs "\") to " ++ k)))))
    else if k = cs "bytes" ∨ k = cs "bytearray" then typeX (cs "can't concat " ++ (kindOf b ++ (cs " to " ++ k)))
    else typeX (cs "unsupported operand type(s) for +: '" ++ (k ++ (cs "' and '" ++ (kindOf b ++ cs "'"))))
def textOf : V → Option T | .str t => some t | _ => none
/-- Both are there and P holds of them, or Q holds. -/
def Both {α : Type} (o p : Option α) (P : α → α → Prop) (Q : Prop) : Prop := (∀ i j, o = some i → p = some j → P i j) ∧ ((o = none ∨ p = none) → Q)
def both {α β : Type} (o p : Option α) (f : α → α → β) (q : β) : β := match o, p with | some i, some j => f i j | _, _ => q
theorem both_iff {α β : Type} {o p : Option α} {P : α → α → Prop} {Q : Prop} {y : β} {f q} (h1 : ∀ i j, P i j ↔ y = f i j) (h2 : Q ↔ y = q) : Both o p P Q ↔ y = both o p f q := by
  unfold Both both
  cases o with
  | none => exact ⟨fun l => h2.1 (l.2 (.inl rfl)), fun l => ⟨fun _ _ e => (by cases e), fun _ => h2.2 l⟩⟩
  | some i => cases p with
    | none => exact ⟨fun l => h2.1 (l.2 (.inr rfl)), fun l => ⟨fun _ _ _ e => (by cases e), fun _ => h2.2 l⟩⟩
    | some j => exact ⟨fun l => (h1 i j).1 (l.1 i j rfl rfl), fun l => ⟨fun _ _ e f => (by cases e; cases f; exact (h1 i j).2 l), fun e => by rcases e with e | e <;> cases e⟩⟩
/-- The sum of two values that are no objects -/
def addV (a b : V) (s : S) : R V :=
  let raws : R V := both (rawOf a) (rawOf b) (fun t u => (.ok (if kindOf a = cs "bytes" then bytesV (t ++ u) else arrayV (t ++ u)), s)) (.error (noAdd a b), s)
  let tuples : R V := both (tupleOf a) (tupleOf b) (fun l m => (.ok (Dt.tupleV (l ++ m)), s)) raws
  let lists : R V := both (listOf a) (listOf b) (fun l m => (.ok (V.list (l ++ m)), s)) tuples
  let texts : R V := both (textOf a) (textOf b) (fun t u => (.ok (.str (t ++ u)), s)) lists
  both (numOf a) (numOf b) (fun i j => (.ok (.int (i + j)), s)) texts
def addM (a b : V) : M V := if known a = true ∧ known b = true then fun _ s => addV a b s else call "+" [a, b]
/-- Two numbers, two texts, two lists, two tuples or two of bytes and bytearray; a pair of other values is a TypeError. An object on either side is asked. -/
def AddAt (a b : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known b = true → (Both (numOf a) (numOf b) (fun i j => y = (Except.ok (V.int (i + j)), s)) <| Both (textOf a) (textOf b) (fun t u => y = (Except.ok (V.str (t ++ u)), s)) <|
  Both (listOf a) (listOf b) (fun l m => y = (Except.ok (V.list (l ++ m)), s)) <| Both (tupleOf a) (tupleOf b) (fun l m => y = (Except.ok (Dt.tupleV (l ++ m)), s)) <|
  Both (rawOf a) (rawOf b) (fun t u => y = (Except.ok (if kindOf a = cs "bytes" then bytesV (t ++ u) else arrayV (t ++ u)), s)) (y = (.error (noAdd a b), s)))) ∧ (¬(known a = true ∧ known b = true) → y = w.ask "+" [a, b] s)
theorem add_iff {a b w s y} : AddAt a b w s y ↔ y = addM a b w s := by
  unfold addM; rw [ite_run]
  exact if_iff (both_iff (fun _ _ => Iff.rfl) (both_iff (fun _ _ => Iff.rfl) (both_iff (fun _ _ => Iff.rfl) (both_iff (fun _ _ => Iff.rfl) (both_iff (fun _ _ => Iff.rfl) Iff.rfl))))) Iff.rfl
/-- `len(v)`: of a text, a container and bytes the number of members; None and a number have none; an object is asked. -/
def lenM (v : V) : M V := match seqOf v with
  | some l => return .int l.length
  | none => if known v = true then raise (typeX (cs "object of type '" ++ (kindOf v ++ cs "' has no len()"))) else call "len" [v]
def LenAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, seqOf v = some l → y = (.ok (.int l.length), s)) ∧ (seqOf v = none →
  (known v = true → y = (.error (typeX (cs "object of type '" ++ (kindOf v ++ cs "' has no len()"))), s)) ∧ (¬known v = true → y = w.ask "len" [v] s))
theorem len_iff {v w s y} : LenAt v w s y ↔ y = lenM v w s := by
  unfold LenAt lenM
  cases seqOf v with
  | some l => exact ⟨fun q => q.1 l rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none =>
    refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `list(v)`: a new list. An object is asked as a whole, not one step at a time. -/
def listM (v : V) : M V := match seqOf v with
  | some l => return V.list l
  | none => if known v = true then raise (noIter v) else call "list" [v]
def ListAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, seqOf v = some l → y = (.ok (V.list l), s)) ∧ (seqOf v = none → (known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → y = w.ask "list" [v] s))
theorem list_iff {v w s y} : ListAt v w s y ↔ y = listM v w s := by
  unfold ListAt listM
  cases seqOf v with
  | some l => exact ⟨fun q => q.1 l rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none =>
    refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The members of l as pairs, when each is a tuple of a text and a value -/
def headed : List V → Option (List (V × V))
  | [] => some []
  | v :: l => match tupleOf v with | some [.str k, x] => (headed l).map ((.str k, x) :: ·) | _ => none
/-- What `dict(v)` takes from a list or tuple, or from an empty value that is no dict: pairs with texts for keys -/
def headedOf (v : V) : Option (List (V × V)) := if isDict v = true then none else (seqOf v).bind headed
/-- `dict(v)`: all else is asked as a whole. -/
def dictM (v : V) : M V := match headedOf v with
  | some l => return dictV (l.foldl (fun a p => store id p.1 p.2 a) [])
  | none => call "dict" [v]
/-- r is a with the pairs of l put into it one after the other: a key that is there already keeps its place and gets the new value. -/
def Stored : List (V × V) → List (V × V) → List (V × V) → Prop | [], a, r => r = a | p :: l, a, r => ∀ b, StoreAt id a p.1 p.2 b → Stored l b r
theorem stored_iff : ∀ l a r, Stored l a r ↔ r = l.foldl (fun a p => store id p.1 p.2 a) a
  | [], _, _ => Iff.rfl
  | p :: l, a, r => ⟨fun q => (stored_iff l _ r).1 (q _ (store_iff.2 rfl)), fun q b h => by rw [store_iff.1 h]; exact (stored_iff l _ r).2 q⟩
def DictAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, headedOf v = some l → ∀ r, Stored l [] r → y = (.ok (dictV r), s)) ∧ (headedOf v = none → y = w.ask "dict" [v] s)
theorem dict_iff {v w s y} : DictAt v w s y ↔ y = dictM v w s := by
  refine (optR_iff (o := headedOf v) (p := fun l => (.ok (dictV (l.foldl (fun a p => store id p.1 p.2 a) [])), s)) (q := w.ask "dict" [v] s) (fun l => ⟨fun q => q _ ((stored_iff l [] _).2 rfl), fun q r h => by rw [(stored_iff l [] r).1 h]; exact q⟩) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold dictM; cases headedOf v <;> rfl
def noIndex (x : V) : X := typeX (cs "'" ++ (kindOf x ++ cs "' object cannot be interpreted as an integer"))
/-- `h.append(x)`: the value of h behind it. A bytearray has an append too, but takes no tuple. -/
def appendM (h x : V) : M V := match listOf h with
  | some l => return V.list (l ++ [x])
  | none => if kindOf h = cs "bytearray" then raise (noIndex x) else do let _ ← method "append" h [x]; return h
def AppendAt (h x : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, listOf h = some l → y = (.ok (V.list (l ++ [x])), s)) ∧ (listOf h = none → (kindOf h = cs "bytearray" → y = (.error (noIndex x), s)) ∧ (¬kindOf h = cs "bytearray" → Got (Method "append" h [x] [] w s) y fun _ s => y = (.ok h, s)))
theorem append_iff {h x w s y} : AppendAt h x w s y ↔ y = appendM h x w s := by
  refine (optR_iff (o := listOf h) (p := fun l => (.ok (V.list (l ++ [x])), s)) (q := (if kindOf h = cs "bytearray" then raise (noIndex x) else do let _ ← method "append" h [x]; return h : M V) w s) (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold appendM; cases listOf h <;> rfl

/-! ### Transport: the attributes, close and getparser (:1118-1124, :1182-1185, :1237-1241) -/
abbrev tr (n : String) : M V := ownA n "Transport"
abbrev Tr {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s n "Transport" y K
def noConn : V := Dt.tupleV [.none, .none]
def transportInit (use_datetime use_builtin_types headers : V) : M V := do
  puts [(cs "self._use_datetime", use_datetime), (cs "self._use_builtin_types", use_builtin_types), (cs "self._connection", noConn)]
  let l ← listM headers
  puts [(cs "self._headers", l), (cs "self._extra_headers", .nil)]
  return .none
/-- The headers are copied to a new list, and the list of the extra headers is new; when the headers cannot be copied, three attributes are set already. -/
def TransportInitAt (d b h : V) (w : World) (s : S) (y : R V) : Prop := Got (ListAt h w (s.put [(cs "self._use_datetime", d), (cs "self._use_builtin_types", b), (cs "self._connection", noConn)])) y fun l s =>
  y = (.ok .none, s.put [(cs "self._headers", l), (cs "self._extra_headers", .nil)])
theorem transportInit_iff {d b h w s y} : TransportInitAt d b h w s y ↔ y = transportInit d b h w s := got_iff (fun _ => list_iff) fun _ _ => Iff.rfl
def getparserT : M V := do call "getparser" [] [(cs "use_datetime", ← tr "self._use_datetime"), (cs "use_builtin_types", ← tr "self._use_builtin_types")]
def GetparserTAt (w : World) (s : S) (y : R V) : Prop := Tr s "self._use_datetime" y fun d => Tr s "self._use_builtin_types" y fun b => y = w.ask "getparser" [] s [(cs "use_datetime", d), (cs "use_builtin_types", b)]
theorem getparserT_iff {w s y} : GetparserTAt w s y ↔ y = getparserT w s := by unfold getparserT; simp only [bind_run]; exact own_iff fun _ => own_iff fun _ => Iff.rfl
def closeT : M V := do
  let (_, connection) ← unpack2 (← tr "self._connection")
  ifV connection (do let _ ← putA "self._connection" noConn; let _ ← method "close" connection []; return .none) (return .none)
/-- A true connection is forgotten first and then closed, so that it is gone also when its close raises. -/
def CloseTAt (w : World) (s : S) (y : R V) : Prop := Tr s "self._connection" y fun p => Unpack2 p w s y fun _ c s => IfV c w s y (fun s => Got (Method "close" c [] [] w (s.put [(cs "self._connection", noConn)])) y fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem closeT_iff {w s y} : CloseTAt w s y ↔ y = closeT w s := by
  unfold closeT; simp only [bind_run]
  refine own_iff fun _ => unpack2_iff fun _ c _ => ifV_iff (fun s => ?_) fun _ => Iff.rfl
  exact got_iff (r := method "close" c [] [] w (s.put [(cs "self._connection", noConn)])) (k := fun _ s => (.ok V.none, s)) (fun _ => method_iff) fun _ _ => Iff.rfl

/-! ### get_host_info (:1197-1215) -/
/-- The host behind an '@', with the header for what is before it -/
def hostInfo (host x509 : V) : M V := do
  let (auth, host) ← unpack2 (← call "urllib.parse._splituser" [host])
  ifV auth (do
    let raw ← call "urllib.parse.unquote_to_bytes" [auth]
    let e ← call "base64.encodebytes" [raw]
    match rawOf e with
    | some t => if ∀ c ∈ t, c < 128 then return Dt.tupleV [host, V.list [Dt.tupleV [st "Authorization", .str (cs "Basic " ++ t.filter fun c => !UnicodeObj.isSpace c)]], x509] else raise badShape
    | none => raise badShape) (return Dt.tupleV [host, .nil, x509])
def getHostInfo (host : V) : M V := isA (tupleOf host).isSome host (cls "tuple") (do let (h, x) ← unpack2 host; hostInfo h x) (hostInfo host (.dict .nil))
/-- t is what is left of the text u without its whitespace: the members that are none, in their order. -/
def NoSpace (u t : T) : Prop := t.Sublist u ∧ (∀ c ∈ t, UnicodeObj.isSpace c = false) ∧ t.length = u.countP fun c => !UnicodeObj.isSpace c
theorem noSpace_iff {u t : T} : NoSpace u t ↔ t = u.filter fun c => !UnicodeObj.isSpace c := by
  constructor
  · rintro ⟨a, b, c⟩
    have : t.filter (fun c => !UnicodeObj.isSpace c) = t := List.filter_eq_self.2 fun x h => by simp [b x h]
    have h := a.filter (fun c => !UnicodeObj.isSpace c)
    rw [this] at h
    exact h.eq_of_length (by rw [c, List.countP_eq_length_filter])
  · rintro rfl
    exact ⟨List.filter_sublist, fun c h => by simpa using (List.mem_filter.1 h).2, by rw [List.countP_eq_length_filter]⟩
def HostInfoAt (host x509 : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "urllib.parse._splituser" [host] s) y fun p s => Unpack2 p w s y fun auth host s => IfV auth w s y
  (fun s => On (w.ask "urllib.parse.unquote_to_bytes" [auth] s) y fun raw s => On (w.ask "base64.encodebytes" [raw] s) y fun e s =>
    (∀ t, rawOf e = some t → ((∀ c ∈ t, c < 128) → ∀ b, NoSpace t b → y = (.ok (Dt.tupleV [host, V.list [Dt.tupleV [st "Authorization", .str (cs "Basic " ++ b)]], x509]), s)) ∧ (¬(∀ c ∈ t, c < 128) → y = (.error badShape, s))) ∧
    (rawOf e = none → y = (.error badShape, s)))
  fun s => y = (.ok (Dt.tupleV [host, .nil, x509]), s)
/-- A tuple is a host and the x509 values, else these are a new empty dict. What is before the '@' becomes the one extra header, in base64 on one line; without it there is none. -/
def GetHostInfoAt (host : V) (w : World) (s : S) (y : R V) : Prop := IsA (tupleOf host).isSome host (cls "tuple") w s y (fun s => Unpack2 host w s y fun h x s => HostInfoAt h x w y s) (HostInfoAt host (.dict .nil) w y)
theorem hostInfo_iff {h x w y s} : HostInfoAt h x w y s ↔ y = hostInfo h x w s := by
  unfold hostInfo; simp only [bind_run]
  refine on_iff fun _ _ => unpack2_iff fun _ host _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  refine on_iff fun _ _ => on_iff fun e s => ?_
  refine (optR_iff (p := fun t => (if ∀ c ∈ t, c < 128 then return Dt.tupleV [host, V.list [Dt.tupleV [st "Authorization", .str (cs "Basic " ++ t.filter fun c => !UnicodeObj.isSpace c)]], x] else raise badShape : M V) w s) (q := (.error badShape, s)) (fun t => ?_) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run]; exact if_iff ⟨fun q => q _ (noSpace_iff.2 rfl), fun q b h => by rw [noSpace_iff.1 h]; exact q⟩ Iff.rfl
  · cases rawOf e <;> rfl
theorem getHostInfo_iff {h w s y} : GetHostInfoAt h w s y ↔ y = getHostInfo h w s := isA_iff (fun _ => by rw [bind_run]; exact unpack2_iff fun _ _ _ => hostInfo_iff) fun _ => hostInfo_iff

/-! ### make_connection (:1223-1231, :1346-1354) -/
/-- `if self._connection and host == self._connection[0]: return self._connection[1]`, else new -/
def reuse (host : V) (new : M V) : M V := do
  ifV (← tr "self._connection") (do ifM (← cmpM .eq host (← itemOf (← tr "self._connection") (.int 0))) (do itemOf (← tr "self._connection") (.int 1)) new) new
def ReuseAt (host : V) (w : World) (s : S) (y : R V) (New : S → Prop) : Prop := Tr s "self._connection" y fun p => IfV p w s y (fun s => Tr s "self._connection" y fun p => Got (ItemOfAt p (.int 0) w s) y fun old s => Got (CmpAt .eq host old w s) y fun r s =>
  IsTrue r w s y (fun s => Tr s "self._connection" y fun p => ItemOfAt p (.int 1) w s y) New) New
theorem reuse_iff {h w s y} {New : S → Prop} {new : M V} (g : ∀ s, New s ↔ y = new w s) : ReuseAt h w s y New ↔ y = reuse h new w s := by
  unfold reuse; simp only [bind_run]
  exact own_iff fun _ => ifV_iff (fun _ => by simp only [bind_run, then_then]; exact own_iff fun _ => got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => by rw [bind_run]; exact own_iff fun _ => itemOf_iff) g) g
def keepConn (host c : V) : M V := do let _ ← putA "self._connection" (Dt.tupleV [host, c]); itemOf (← tr "self._connection") (.int 1)
theorem keepConn_run {h c w s} : keepConn h c w s = (.ok c, s.put [(cs "self._connection", Dt.tupleV [h, c])]) := rfl
def makeConnection (host : V) : M V := reuse host do
  let (chost, extra, _) ← unpack3 (← call "self.get_host_info" [host])
  let _ ← putA "self._extra_headers" extra
  keepConn host (← call "http.client.HTTPConnection" [chost])
/-- The connection that is there is used again for a host that is equal to its own. Else a new one is made and kept with the host as it was given; the extra headers are changed before. -/
def MakeConnectionAt (host : V) (w : World) (s : S) (y : R V) : Prop := ReuseAt host w s y fun s => On (w.ask "self.get_host_info" [host] s) y fun i s => Unpack3 i w s y fun chost extra _ s =>
  On (w.ask "http.client.HTTPConnection" [chost] (s.put [(cs "self._extra_headers", extra)])) y fun c s => y = (.ok c, s.put [(cs "self._connection", Dt.tupleV [host, c])])
theorem makeConnection_iff {h w s y} : MakeConnectionAt h w s y ↔ y = makeConnection h w s :=
  reuse_iff fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack3_iff fun _ _ _ _ => on_iff fun _ _ => Iff.rfl
def twiceX (k : T) : X := typeX (cs "http.client.HTTPSConnection() got multiple values for keyword argument '" ++ (k ++ cs "'"))
/-- The keys as names of arguments, when all are texts -/
def words : List (V × V) → Option (List (T × V))
  | [] => some []
  | (.str k, v) :: l => (words l).map ((k, v) :: ·)
  | _ => none
def httpsWith (chost context : V) (l : List (V × V)) : M V :=
  if l.any (fun p => decide (p.1 = st "context")) = true then raise (twiceX (cs "context")) else match words l with
  | some kw => call "http.client.HTTPSConnection" [chost, .none] ((cs "context", context) :: kw)
  | none => raise (typeX (cs "keywords must be strings"))
/-- A second context is an error, and so is a key that is no str. -/
def HttpsAt (chost context : V) (l : List (V × V)) (w : World) (s : S) (y : R V) : Prop := ((∃ p ∈ l, p.1 = st "context") → y = (.error (twiceX (cs "context")), s)) ∧ (¬(∃ p ∈ l, p.1 = st "context") →
  (∀ kw : List (T × V), l = kw.map (fun p => (.str p.1, p.2)) → y = w.ask "http.client.HTTPSConnection" [chost, .none] s ((cs "context", context) :: kw)) ∧ ((∀ kw : List (T × V), l ≠ kw.map (fun p => (.str p.1, p.2))) → y = (.error (typeX (cs "keywords must be strings")), s)))
theorem words_iff : ∀ {l kw}, words l = some kw ↔ l = kw.map (fun p => (.str p.1, p.2))
  | [], kw => by cases kw <;> simp [words]
  | (k, v) :: l, kw => by
    cases k with
    | str t =>
      cases kw with
      | nil => simp [words]
      | cons q kw =>
        obtain ⟨a, b⟩ := q
        simp only [words, Option.map_eq_some_iff, words_iff (l := l), List.map_cons, List.cons.injEq, Prod.mk.injEq, V.str.injEq]
        constructor
        · rintro ⟨x, e, ⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, e⟩
        · rintro ⟨⟨rfl, rfl⟩, e⟩; exact ⟨kw, e, ⟨rfl, rfl⟩, rfl⟩
    | _ => cases kw <;> simp [words]
theorem https_iff {h c l w s y} : HttpsAt h c l w s y ↔ y = httpsWith h c l w s := by
  unfold httpsWith; rw [ite_run]
  have e : l.any (fun p => decide (p.1 = st "context")) = true ↔ ∃ p ∈ l, p.1 = st "context" := by simp
  simp only [e]
  refine if_iff Iff.rfl ?_
  cases z : words l with
  | none =>
    have n : ∀ kw : List (T × V), l ≠ kw.map (fun p => (.str p.1, p.2)) := fun kw e => by rw [words_iff.2 e] at z; cases z
    exact ⟨fun q => q.2 n, fun q => ⟨fun kw e => absurd e (n kw), fun _ => q⟩⟩
  | some kw =>
    have e := words_iff.1 z
    refine ⟨fun q => q.1 kw e, fun q => ⟨fun k h => ?_, fun n => absurd e (n kw)⟩⟩
    rw [words_iff.2 h] at z; cases z; exact q
/-- The mapping behind `**`; an object is asked for its keys and members in one step. -/
def starred (v : V) (k : List (V × V) → M V) : M V := match pairsOf v with
  | some l => fun w s => k (textKeys s l) w s
  | none => if known v = true then raise (noMapping v) else do match pairsOf (← call "**" [v]) with | some l => fun w s => k (textKeys s l) w s | none => raise badShape
def Starred (v : V) (w : World) (s : S) (y : R V) (K : List (V × V) → S → Prop) : Prop := (∀ l, pairsOf v = some l → K (textKeys s l) s) ∧ (pairsOf v = none → (known v = true → y = (.error (noMapping v), s)) ∧
  (¬known v = true → On (w.ask "**" [v] s) y fun d s => (∀ l, pairsOf d = some l → K (textKeys s l) s) ∧ (pairsOf d = none → y = (.error badShape, s))))
theorem starred_iff {v w s y} {K : List (V × V) → S → Prop} {k : List (V × V) → M V} (h : ∀ l s, K l s ↔ y = k l w s) : Starred v w s y K ↔ y = starred v k w s := by
  have g : ∀ d s, ((∀ l, pairsOf d = some l → K (textKeys s l) s) ∧ (pairsOf d = none → y = (.error badShape, s))) ↔ y = (match pairsOf d with | some l => fun w s => k (textKeys s l) w s | none => raise badShape : M V) w s := fun d s =>
    (optR_iff (p := fun l => k (textKeys s l) w s) (q := (.error badShape, s)) (fun _ => h _ _) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by cases pairsOf d <;> rfl)))
  refine (optR_iff (p := fun l => k (textKeys s l) w s) (q := (if known v = true then raise (noMapping v) else do match pairsOf (← call "**" [v]) with | some l => fun w s => k (textKeys s l) w s | none => raise badShape : M V) w s) (fun _ => h _ _) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => g _ _)
  · unfold starred; cases pairsOf v <;> rfl
def safeInit (use_datetime use_builtin_types headers context : V) : M V := do
  let _ ← transportInit use_datetime use_builtin_types headers
  putA "self.context" context
/-- As for a Transport, and then the context -/
def SafeInitAt (d b h c : V) (w : World) (s : S) (y : R V) : Prop := Got (TransportInitAt d b h w s) y fun _ s => y = (.ok .none, s.put [(cs "self.context", c)])
theorem safeInit_iff {d b h c w s y} : SafeInitAt d b h c w s y ↔ y = safeInit d b h c w s := by unfold safeInit; rw [bind_run]; exact got_iff (fun _ => transportInit_iff) fun _ _ => Iff.rfl
def noHttps : X := builtinX "NotImplementedError" ["RuntimeError"] (cs "your version of http.client doesn't support HTTPS")
def safeConnection (host : V) : M V := reuse host do
  ifM (← call "hasattr" [cls "http.client", st "HTTPSConnection"]) (do
    let (chost, extra, x509) ← unpack3 (← call "self.get_host_info" [host])
    let _ ← putA "self._extra_headers" extra
    let context ← ownA "self.context" "SafeTransport"
    let c ← ifV x509 (starred x509 (httpsWith chost context)) (httpsWith chost context [])
    keepConn host c) (raise noHttps)
/-- As `MakeConnectionAt`, with an HTTPSConnection, that gets the host, None, the context and the x509 values by their names. Without https it is an error. -/
def SafeConnectionAt (host : V) (w : World) (s : S) (y : R V) : Prop := ReuseAt host w s y fun s => On (w.ask "hasattr" [cls "http.client", st "HTTPSConnection"] s) y fun h s => IsTrue h w s y (fun s =>
  On (w.ask "self.get_host_info" [host] s) y fun i s => Unpack3 i w s y fun chost extra x509 s => Own (s.put [(cs "self._extra_headers", extra)]) "self.context" "SafeTransport" y fun ctx =>
  Got (fun z : R V => IfV x509 w (s.put [(cs "self._extra_headers", extra)]) z (fun s => Starred x509 w s z fun l s => HttpsAt chost ctx l w s z) fun s => HttpsAt chost ctx [] w s z) y fun c s => y = (.ok c, s.put [(cs "self._connection", Dt.tupleV [host, c])])) fun s => y = (.error noHttps, s)
theorem safeConnection_iff {h w s y} : SafeConnectionAt h w s y ↔ y = safeConnection h w s :=
  reuse_iff fun _ => by
    simp only [bind_run]
    exact on_iff fun _ _ => ifM_iff (fun _ => by
      simp only [bind_run]
      exact on_iff fun _ _ => unpack3_iff fun _ _ _ _ => own_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => starred_iff fun _ _ => https_iff) fun _ => https_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl

/-! ### The request (:1252-1295) -/
def pair (a : String) (b : V) : V := Dt.tupleV [st a, b]
/-- `headers.append(("User-Agent", self.user_agent))`: append is looked up first. -/
def agent (headers : V) : M V := if (listOf headers).isSome = true ∨ known headers = false then do appendM headers (pair "User-Agent" (← tr "self.user_agent")) else raise (attrX headers "append")
def AgentAt (h : V) (w : World) (s : S) (z : R V) : Prop := ((listOf h).isSome = true ∨ known h = false → Tr s "self.user_agent" z fun u => AppendAt h (pair "User-Agent" u) w s z) ∧ (¬((listOf h).isSome = true ∨ known h = false) → z = (.error (attrX h "append"), s))
theorem agent_iff {h w s y} : AgentAt h w s y ↔ y = agent h w s := by
  unfold agent; rw [ite_run]; exact if_iff (by rw [bind_run]; exact own_iff fun _ => append_iff) Iff.rfl
def sendRest (connection request_body headers : V) : M V := do
  let headers ← appendM headers (pair "Content-Type" (st "text/xml"))
  let headers ← agent headers
  let _ ← call "self.send_headers" [connection, headers]
  let _ ← call "self.send_content" [connection, request_body]
  return connection
def putPlain (connection handler request_body headers : V) : M V := do let _ ← method "putrequest" connection [st "POST", handler]; sendRest connection request_body headers
def putRequest (connection handler request_body headers : V) : M V := do
  ifV (← tr "self.accept_gzip_encoding") (do ifV (← glob "gzip") (do
    let _ ← method "putrequest" connection [st "POST", handler] [(cs "skip_accept_encoding", .bool true)]
    sendRest connection request_body (← appendM headers (pair "Accept-Encoding" (st "gzip")))) (putPlain connection handler request_body headers)) (putPlain connection handler request_body headers)
def sendRequest (host handler request_body debug : V) : M V := do
  let connection ← call "self.make_connection" [host]
  let headers ← addM (← tr "self._headers") (← tr "self._extra_headers")
  ifV debug (do let _ ← method "set_debuglevel" connection [.int 1]; putRequest connection handler request_body headers) (putRequest connection handler request_body headers)
def SendRestAt (c body h : V) (w : World) (s : S) (y : R V) : Prop := Got (AppendAt h (pair "Content-Type" (st "text/xml")) w s) y fun h s =>
  Got (AgentAt h w s) y fun h s =>
  On (w.ask "self.send_headers" [c, h] s) y fun _ s => On (w.ask "self.send_content" [c, body] s) y fun _ s => y = (.ok c, s)
def PutPlainAt (c handler body h : V) (w : World) (y : R V) (s : S) : Prop := Got (Method "putrequest" c [st "POST", handler] [] w s) y fun _ s => SendRestAt c body h w s y
def PutRequestAt (c handler body h : V) (w : World) (y : R V) (s : S) : Prop := Tr s "self.accept_gzip_encoding" y fun a => IfV a w s y (fun s => Glob s "gzip" y fun g => IfV g w s y (fun s =>
  Got (Method "putrequest" c [st "POST", handler] [(cs "skip_accept_encoding", .bool true)] w s) y fun _ s => Got (AppendAt h (pair "Accept-Encoding" (st "gzip")) w s) y fun h s => SendRestAt c body h w s y) (PutPlainAt c handler body h w y)) (PutPlainAt c handler body h w y)
/-- The headers are those of the transport, the extra ones, Accept-Encoding when gzip is wanted and there, Content-Type and User-Agent, in a new list; then the content is sent, and the answer is the connection. -/
def SendRequestAt (host handler body debug : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.make_connection" [host] s) y fun c s => Tr s "self._headers" y fun a => Tr s "self._extra_headers" y fun b => Got (AddAt a b w s) y fun h s =>
  IfV debug w s y (fun s => Got (Method "set_debuglevel" c [.int 1] [] w s) y fun _ s => PutRequestAt c handler body h w y s) (PutRequestAt c handler body h w y)
theorem sendRest_iff {c b h w s y} : SendRestAt c b h w s y ↔ y = sendRest c b h w s := by
  unfold sendRest; simp only [bind_run]
  exact got_iff (fun _ => append_iff) fun _ _ => got_iff (fun _ => agent_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
theorem putPlain_iff {c g b h w s y} : PutPlainAt c g b h w y s ↔ y = putPlain c g b h w s := by unfold putPlain; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => sendRest_iff
theorem putRequest_iff {c g b h w s y} : PutRequestAt c g b h w y s ↔ y = putRequest c g b h w s := by
  unfold putRequest; rw [bind_run]
  exact own_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact glob_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => append_iff) fun _ _ => sendRest_iff) fun _ => putPlain_iff) fun _ => putPlain_iff
theorem sendRequest_iff {h g b d w s y} : SendRequestAt h g b d w s y ↔ y = sendRequest h g b d w s := by
  unfold sendRequest; simp only [bind_run]
  exact on_iff fun _ _ => own_iff fun _ => own_iff fun _ => got_iff (fun _ => add_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => putRequest_iff) fun _ => putRequest_iff
def putHeader (connection p : V) : M V := do let (key, val) ← unpack2 p; method "putheader" connection [key, val]
def sendHeaders (n : Nat) (connection headers : V) : M V := do let _ ← forV headers (putHeader connection) n; return .none
/-- For each header in its order the connection gets one putheader, with the key and the value. -/
def SendHeadersAt (n : Nat) (c h : V) (w : World) (s : S) (y : R V) : Prop :=
  Got (ForV h (fun p s y => Unpack2 p w s y fun k v s => Method "putheader" c [k, v] [] w s y) n w s) y fun _ s => y = (.ok .none, s)
theorem sendHeaders_iff {n c h w s y} : SendHeadersAt n c h w s y ↔ y = sendHeaders n c h w s := got_iff (fun _ => forV_iff fun _ _ _ => by unfold putHeader; rw [bind_run]; exact unpack2_iff fun _ _ _ => method_iff) fun _ _ => Iff.rfl
theorem sendHeaders_settled (c h : V) : Settled fun n => sendHeaders n c h := settled fun _ => le_bind (forV_le fun _ => le_refl _) fun _ => le_refl _
/-- `connection.putheader("Content-Length", str(len(request_body)))` and endheaders -/
def finish (connection request_body : V) : M V := do
  if known connection = true then raise (attrX connection "putheader") else do
    let n ← lenM request_body
    let _ ← method "putheader" connection [st "Content-Length", .str (← strM n)]
    let _ ← method "endheaders" connection [request_body]
    return .none
def zipped (connection request_body : V) : M V := do
  let _ ← method "putheader" connection [st "Content-Encoding", st "gzip"]
  finish connection (← call "gzip_encode" [request_body])
def sendContent (connection request_body : V) : M V := do
  let plain := finish connection request_body
  if (← tr "self.encode_threshold") = .none then plain else do
    ifM (← cmpM .lt (← tr "self.encode_threshold") (← lenM request_body)) (do ifV (← glob "gzip") (zipped connection request_body) plain) plain
def FinishAt (c body : V) (w : World) (y : R V) (s : S) : Prop := (known c = true → y = (.error (attrX c "putheader"), s)) ∧ (¬known c = true → Got (LenAt body w s) y fun n s => Str n w s y fun t s =>
  Got (Method "putheader" c [st "Content-Length", .str t] [] w s) y fun _ s => Got (Method "endheaders" c [body] [] w s) y fun _ s => y = (.ok .none, s))
/-- Only a body longer than a threshold that is not None is sent with gzip, when there is one, and then the header says so. The length is that of what is sent. -/
def SendContentAt (c body : V) (w : World) (s : S) (y : R V) : Prop := Tr s "self.encode_threshold" y fun t => (t = .none → FinishAt c body w y s) ∧ (¬t = .none → Tr s "self.encode_threshold" y fun t => Got (LenAt body w s) y fun n s => Got (CmpAt .lt t n w s) y fun r s =>
  IsTrue r w s y (fun s => Glob s "gzip" y fun g => IfV g w s y (fun s => Got (Method "putheader" c [st "Content-Encoding", st "gzip"] [] w s) y fun _ s => On (w.ask "gzip_encode" [body] s) y fun z s => FinishAt c z w y s) (FinishAt c body w y)) (FinishAt c body w y))
theorem finish_iff {c b w s y} : FinishAt c b w y s ↔ y = finish c b w s := by
  unfold finish; rw [ite_run]
  exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => str_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl)
theorem sendContent_iff {c b w s y} : SendContentAt c b w s y ↔ y = sendContent c b w s := by
  unfold sendContent; rw [bind_run]
  refine own_iff fun _ => ?_
  rw [ite_run]
  refine if_iff finish_iff ?_
  simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => by rw [bind_run]; exact glob_iff fun _ => ifV_iff (fun _ => by unfold zipped; simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => finish_iff) fun _ => finish_iff) fun _ => finish_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
