import PyLean.TextLibs.Ft.Move

/-! Lib/shelve.py (:70-266), in the frame of Pdb/Out.lean

The dict-like object self.dict is asked by calls whatever it is, also when it is a plain dict or None: `keys`, `len`, `in`, `[]`, `[]=`, `del []`, `close`, `hasattr` and so on. The cache is a dict of the module's own, whose pairs are in the state, as in Xs/Base.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-! ### Attributes, encode, decode -/
def sa (n : String) : M V := ownA ("self." ++ n) "Shelf"
def Sa {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s ("self." ++ n) "Shelf" y K
theorem sa_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Sa s n y K ↔ y = Then (sa n w s) k := own_iff h
/-- `key.encode(self.keyencoding)`: encode is looked up before the encoding is read. -/
def encodeK (k : V) : M V := onSome (textOf k) (fun t => do textAs t (← sa "keyencoding")) (do let f ← method ".encode" k []; callK f [← sa "keyencoding"] [])
def EncodeK (k : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf k) (fun t => Sa s "keyencoding" y fun e => TextAs t e s y) (Got (Method ".encode" k [] [] w s) y fun f s => Sa s "keyencoding" y fun e => CallK f [e] [] w s y)
theorem encodeK_iff {k w s y} : EncodeK k w s y ↔ y = encodeK k w s := onSome_iff (fun _ => by rw [bind_run]; exact sa_iff fun _ => textAs_iff) (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => sa_iff fun _ => callK_iff)
def notUtf8 (c : String) (m : String) : X := builtinX c ["UnicodeError", "ValueError"] (cs m)
/-- `b.decode('utf-8')`, by the codec of UnicodeObj/CodecUtf8.lean -/
def fromUtf8 (t : T) : M V := match UnicodeObj.utf8Decode t .strict with | .ok u => return .str u | .error (.named c m) => raise (notUtf8 c m) | .error _ => raise badShape
def FromUtf8 (t : T) (s : S) (y : R V) : Prop := (∀ u, UnicodeObj.utf8Decode t .strict = .ok u → y = (.ok (.str u), s)) ∧ (∀ c m, UnicodeObj.utf8Decode t .strict = .error (.named c m) → y = (.error (notUtf8 c m), s)) ∧
  ((∀ u, UnicodeObj.utf8Decode t .strict ≠ .ok u) → (∀ c m, UnicodeObj.utf8Decode t .strict ≠ .error (.named c m)) → y = (.error badShape, s))
theorem fromUtf8_iff {t w s y} : FromUtf8 t s y ↔ y = fromUtf8 t w s := by
  unfold FromUtf8 fromUtf8
  generalize UnicodeObj.utf8Decode t .strict = r
  rcases r with e | u
  · by_cases h : ∃ c m, e = .named c m
    · obtain ⟨c, m, rfl⟩ := h
      exact ⟨fun q => q.2.1 c m rfl, fun q => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e; exact q), fun _ n => absurd rfl (n c m)⟩⟩
    · have n : ∀ c m, (Except.error e : Py UnicodeObj.Str) ≠ .error (.named c m) := fun c m q => h ⟨c, m, by cases q; rfl⟩
      refine Iff.trans ⟨fun q => q.2.2 (fun _ e => by cases e) n, fun q => ⟨fun _ e => (by cases e), fun c m e => absurd e (n c m), fun _ _ => q⟩⟩ ?_
      cases e <;> first | exact Iff.rfl | exact absurd rfl (n _ _)
  · exact ⟨fun q => q.1 u rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun _ _ e => (by cases e), fun n => absurd rfl (n u)⟩⟩
def noDecoding (e : V) : X := typeX (cs "decode() argument 'encoding' must be str, not " ++ (if e = .none then cs "None" else kindOf e))
/-- `b.decode(e)` for bytes. The codecs utf-8, latin-1 and ascii are said, in every spelling that CPython knows without its registry. -/
def bytesAs (t : T) (e : V) : M V := if utf8E e = true then fromUtf8 t else if asciiE e = true then asciiOf (bytesV t) else if latinE e = true then return .str t else if (textOf e).isSome = false ∧ known e = true then raise (noDecoding e) else raise badShape
def BytesAs (t : T) (e : V) (w : World) (s : S) (y : R V) : Prop := (utf8E e = true → FromUtf8 t s y) ∧ (¬utf8E e = true → (asciiE e = true → AsciiAt (bytesV t) w s y) ∧ (¬asciiE e = true → (latinE e = true → y = (.ok (.str t), s)) ∧ (¬latinE e = true →
  ((textOf e).isSome = false ∧ known e = true → y = (.error (noDecoding e), s)) ∧ (¬((textOf e).isSome = false ∧ known e = true) → y = (.error badShape, s)))))
theorem bytesAs_iff {t e w s y} : BytesAs t e w s y ↔ y = bytesAs t e w s := by unfold bytesAs; simp only [ite_run]; exact if_iff fromUtf8_iff (if_iff ascii_iff (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)))
/-- `k.decode(self.keyencoding)` -/
def decodeK (k : V) : M V := onSome (rawOf k) (fun t => do bytesAs t (← sa "keyencoding")) (do let f ← method ".decode" k []; callK f [← sa "keyencoding"] [])
def DecodeK (k : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf k) (fun t => Sa s "keyencoding" y fun e => BytesAs t e w s y) (Got (Method ".decode" k [] [] w s) y fun f s => Sa s "keyencoding" y fun e => CallK f [e] [] w s y)
theorem decodeK_iff {k w s y} : DecodeK k w s y ↔ y = decodeK k w s := onSome_iff (fun _ => by rw [bind_run]; exact sa_iff fun _ => bytesAs_iff) (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => sa_iff fun _ => callK_iff)
def quiet {α : Type} (m : M α) : M V := do let _ ← m; return .none
def Quiet {α : Type} (P : R α → Prop) (y : R V) : Prop := Got P y fun _ s => y = (.ok .none, s)
theorem quiet_iff {α : Type} {P : R α → Prop} {m : M α} {w s y} (h : ∀ x, P x ↔ x = m w s) : Quiet P y ↔ y = quiet m w s := got_iff h fun _ _ => Iff.rfl

/-! ### _ClosedDict (:70-78), __enter__ -/
def closed (_ : List V) : M V := raise (builtinX "ValueError" [] (cs "invalid operation on closed shelf"))
def closedRepr : M V := return st "<Closed Dictionary>"
def shelfEnter : M V := return cls "self"

/-! ### __init__ (:88-106) -/
def notTogether : X := builtinX "ShelveError" [] (cs "serializer and deserializer must be defined together")
/-- The attributes of __init__ before the two functions. The cache is a new dict, which is no dict that was there before. -/
def begun (d p wb ke : V) : List (T × V) := [(cs "self.dict", d), (cs "self._protocol", p), (cs "self.writeback", wb), (cs "self.cache", dictV []), (cs "the dict self.cache", cls "a new dict"), (cs "self.keyencoding", ke)]
def puts (l : List (T × V)) : M Unit := fun _ s => (.ok (), s.put l)
def shelfInit (d p wb ke ser de : V) : M V := do
  puts (begun d (if p = .none then .int 5 else p) wb ke)
  if ser = .none ∧ de = .none then do puts [(cs "self.serializer", cls "dumps"), (cs "self.deserializer", cls "loads")]; return .none
  else if ser = .none ∨ de = .none then raise notTogether
  else do puts [(cs "self.serializer", ser), (cs "self.deserializer", de)]; return .none
/-- DEFAULT_PROTOCOL is 5. Of the two functions both or none are given; the other attributes are set also when one is missing. -/
def ShelfInitAt (d p wb ke ser de : V) (_ : World) (s : S) (y : R V) : Prop := ∀ q, (p = .none → q = .int 5) → (¬p = .none → q = p) →
  (ser = .none ∧ de = .none → y = (.ok .none, s.put (begun d q wb ke ++ [(cs "self.serializer", cls "dumps"), (cs "self.deserializer", cls "loads")]))) ∧
  (¬(ser = .none ∧ de = .none) → (ser = .none ∨ de = .none → y = (.error notTogether, s.put (begun d q wb ke))) ∧ (¬(ser = .none ∨ de = .none) → y = (.ok .none, s.put (begun d q wb ke ++ [(cs "self.serializer", ser), (cs "self.deserializer", de)]))))
theorem shelfInit_iff {d p wb ke ser de w s y} : ShelfInitAt d p wb ke ser de w s y ↔ y = shelfInit d p wb ke ser de w s := by
  have e : ShelfInitAt d p wb ke ser de w s y ↔ _ := ⟨fun h => h (if p = .none then .int 5 else p) (fun q => if_pos q) (fun q => if_neg q), fun h q a b => by
    have : q = if p = .none then .int 5 else p := by split <;> rename_i c; exact a c; exact b c
    rw [this]; exact h⟩
  rw [e]
  unfold shelfInit; simp only [bind_run, ite_run]
  exact if_iff (by simp only [puts, then_ok, put_put]; rfl) (if_iff Iff.rfl (by simp only [puts, then_ok, put_put]; rfl))

/-! ### The dict-like object (:108-121) -/
/-- `key.encode(self.keyencoding) in self.dict` -/
def inDict (k : V) : M V := do let e ← encodeK k; let d ← sa "dict"; call "in" [e, d]
def InDict (k : V) (w : World) (s : S) (y : R V) : Prop := Got (EncodeK k w s) y fun e s => Sa s "dict" y fun d => y = w.ask "in" [e, d] s
theorem inDict_iff {k w s y} : InDict k w s y ↔ y = inDict k w s := by unfold inDict; simp only [bind_run]; exact got_iff (fun _ => encodeK_iff) fun _ _ => sa_iff fun _ => Iff.rfl
def shelfIter (n : Nat) : M V := inGen (do let d ← sa "dict"; let ks ← call "keys" [d]; forA ks (fun k _ => do let t ← decodeK k; let _ ← call "yield" [t]; return .none) n .none)
/-- Each key is decoded when it is its turn. -/
def ShelfIterAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := InGen (fun x => Sa s "dict" x fun d => On (w.ask "keys" [d] s) x fun ks s => ForA ks (fun k _ s z => Got (DecodeK k w s) z fun t s => On (w.ask "yield" [t] s) z fun _ s => z = (.ok .none, s)) n .none w s x) y
theorem shelfIter_iff {n w s y} : ShelfIterAt n w s y ↔ y = shelfIter n w s := inGen_iff fun _ => by
  simp only [bind_run]; exact sa_iff fun _ => on_iff fun _ _ => forA_iff (body := fun k _ => do let t ← decodeK k; let _ ← call "yield" [t]; return V.none) fun _ _ _ _ => by simp only [bind_run]; exact got_iff (fun _ => decodeK_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
theorem shelfIter_settled : Settled shelfIter := settled fun _ => le_try (by decide) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => forA_le fun _ _ => le_refl _) fun _ => le_refl _
def shelfLen : M V := do let d ← sa "dict"; call "len" [d]
def ShelfLenAt (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => y = w.ask "len" [d] s
theorem shelfLen_iff {w s y} : ShelfLenAt w s y ↔ y = shelfLen w s := by unfold shelfLen; rw [bind_run]; exact sa_iff fun _ => Iff.rfl
def shelfGet (k d : V) : M V := do let b ← inDict k; ifV b (call "self.__getitem__" [k]) (return d)
def ShelfGetAt (k d : V) (w : World) (s : S) (y : R V) : Prop := Got (InDict k w s) y fun b s => IfV b w s y (fun s => y = w.ask "self.__getitem__" [k] s) fun s => y = (.ok d, s)
theorem shelfGet_iff {k d w s y} : ShelfGetAt k d w s y ↔ y = shelfGet k d w s := by unfold shelfGet; rw [bind_run]; exact got_iff (fun _ => inDict_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### __getitem__, __setitem__, __delitem__ (:123-144) -/
def kept (k v : V) : M V := do let b ← sa "writeback"; ifV b (putIn "self.cache" "Shelf" k v) (return .none)
/-- `if self.writeback: self.cache[k] = v` -/
def Kept (k v : V) (w : World) (s : S) (y : R V) : Prop := Sa s "writeback" y fun b => IfV b w s y (PutIn "self.cache" "Shelf" k v w · y) fun s => y = (.ok .none, s)
theorem kept_iff {k v w s y} : Kept k v w s y ↔ y = kept k v w s := by unfold kept; rw [bind_run]; exact sa_iff fun _ => ifV_iff (fun _ => putIn_iff) fun _ => Iff.rfl
def fetch (k : V) : M V := do
  let d ← sa "dict"
  let b ← encodeK k
  let f ← call "[]" [d, b]
  let g ← sa "deserializer"
  let v ← callK g [f] []
  let _ ← kept k v
  return v
def Fetch (k : V) (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => Got (EncodeK k w s) y fun b s => On (w.ask "[]" [d, b] s) y fun f s => Sa s "deserializer" y fun g => Got (CallK g [f] [] w s) y fun v s => Got (Kept k v w s) y fun _ s => y = (.ok v, s)
theorem fetch_iff {k w s y} : Fetch k w s y ↔ y = fetch k w s := by
  unfold fetch; simp only [bind_run]; exact sa_iff fun _ => got_iff (fun _ => encodeK_iff) fun _ _ => on_iff fun _ _ => sa_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => got_iff (fun _ => kept_iff) fun _ _ => Iff.rfl
def getItem (k : V) : M V := do let r ← tryX (getIn "self.cache" "Shelf" k) ["KeyError"] fun _ => return Option.none; onSome r (fun v => return v) (fetch k)
/-- What the cache has is given as it is. A KeyError of the hash of the key counts as a key that is not in the cache. -/
def GetItemAt (k : V) (w : World) (s : S) (y : R V) : Prop := Tried (GetIn "self.cache" "Shelf" k w s) ["KeyError"] y (fun _ s => Fetch k w s y) fun r s => OnSome r (fun v => y = (.ok v, s)) (Fetch k w s y)
theorem getItem_iff {k w s y} : GetItemAt k w s y ↔ y = getItem k w s := by
  refine (tried_iff (g := fun _ s => fetch k w s) (k := fun r s => onSome r (fun v => return v) (fetch k) w s) (fun _ => getIn_iff) (fun _ _ => fetch_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) fetch_iff).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold getItem; rw [bind_run, try_run]
  rcases getIn "self.cache" "Shelf" k w s with ⟨e | r, s'⟩
  · unfold Else; dsimp only; split <;> rfl
  · rfl
def setItem (k v : V) : M V := do
  let _ ← kept k v
  let f ← sa "serializer"
  let p ← sa "_protocol"
  let b ← callK f [v, p] []
  let d ← sa "dict"
  let e ← encodeK k
  quiet (call "[]=" [d, e, b])
/-- The value is made to bytes before the key. -/
def SetItemAt (k v : V) (w : World) (s : S) (y : R V) : Prop := Got (Kept k v w s) y fun _ s => Sa s "serializer" y fun f => Sa s "_protocol" y fun p => Got (CallK f [v, p] [] w s) y fun b s => Sa s "dict" y fun d => Got (EncodeK k w s) y fun e s =>
  Quiet (· = w.ask "[]=" [d, e, b] s) y
theorem setItem_iff {k v w s y} : SetItemAt k v w s y ↔ y = setItem k v w s := by
  unfold setItem; simp only [bind_run]
  exact got_iff (fun _ => kept_iff) fun _ _ => sa_iff fun _ => sa_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => sa_iff fun _ => got_iff (fun _ => encodeK_iff) fun _ _ => quiet_iff fun _ => Iff.rfl
/-- `del self.cache[k]`, where a key that is not there is no error, as the KeyError is caught -/
def delIn (k : V) : M V := do
  let _ ← sa "cache"
  let i ← whichM "self.cache"
  let l ← hashedD "self.cache" i k
  onSome (← (fun _ s => (.ok (findIn s k l), s) : M (Option V))) (fun _ w s => writeD "self.cache" i (eraseK (keyText s) k l) w s) (return .none)
def DelIn (k : V) (w : World) (s : S) (y : R V) : Prop := Sa s "cache" y fun _ => ∀ i, i = whichD "self.cache" s → HashedD "self.cache" i k w s y fun l s => FindIn s k l (fun _ => ∀ r, Erased (keyText s) l k r → WriteD "self.cache" i r s y) (y = (.ok .none, s))
theorem delIn_iff {k w s y} : DelIn k w s y ↔ y = delIn k w s := by
  unfold delIn DelIn; simp only [bind_run, which_run, then_ok, forall_eq]
  refine sa_iff fun _ => hashedD_iff fun l s' => (findIn_iff (p := fun _ => writeD "self.cache" (whichD "self.cache" s) (eraseK (keyText s') k l) w s') (q := (.ok .none, s')) (fun _ => by simp only [erased_iff, forall_eq]; exact writeD_iff) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findIn s' k l <;> rfl
def delItem (k : V) : M V := do
  let d ← sa "dict"
  let b ← encodeK k
  let _ ← call "del []" [d, b]
  tryX (quiet (delIn k)) ["KeyError"] fun _ => return .none
/-- A key that self.dict has not is an error of self.dict, one that the cache has not is none. -/
def DelItemAt (k : V) (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => Got (EncodeK k w s) y fun b s => On (w.ask "del []" [d, b] s) y fun _ s => Tried (Quiet (DelIn k w s)) ["KeyError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem delItem_iff {k w s y} : DelItemAt k w s y ↔ y = delItem k w s := by
  unfold delItem; simp only [bind_run, try_run]
  exact sa_iff fun _ => got_iff (fun _ => encodeK_iff) fun _ _ => on_iff fun _ _ => tried_iff (fun _ => quiet_iff fun _ => delIn_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### close, __exit__, __del__ (:149-174) -/
def shelfExit (_ _ _ : V) : M V := quiet (call "self.close")
def ShelfExitAt (_ _ _ : V) (w : World) (s : S) (y : R V) : Prop := Quiet (· = w.ask "self.close" [] s) y
theorem shelfExit_iff {a b c w s y} : ShelfExitAt a b c w s y ↔ y = shelfExit a b c w s := quiet_iff fun _ => Iff.rfl
/-- The `finally` of close: self.dict is a closed dict, or None when this cannot be made; what the body gave or raised goes on. -/
def thenClosed (m : M V) : M V := fun w s => match m w s with
  | (r, s) => match w.ask "_ClosedDict" [] s with | (.ok c, s) => (r, s.put [(cs "self.dict", c)]) | (.error _, s) => (r, s.put [(cs "self.dict", .none)])
def ThenClosed (P : R V → Prop) (w : World) (y : R V) : Prop := ∀ r s, P (r, s) → (∀ c s', w.ask "_ClosedDict" [] s = (.ok c, s') → y = (r, s'.put [(cs "self.dict", c)])) ∧ ∀ e s', w.ask "_ClosedDict" [] s = (.error e, s') → y = (r, s'.put [(cs "self.dict", .none)])
theorem thenClosed_iff {P m w s y} (h : ∀ x, P x ↔ x = m w s) : ThenClosed P w y ↔ y = thenClosed m w s := by
  unfold ThenClosed thenClosed; simp only [h]
  rcases m w s with ⟨r, s1⟩
  refine Iff.trans ⟨fun q => q r s1 rfl, fun q r' s' e => by cases e; exact q⟩ ?_
  dsimp only
  rcases w.ask "_ClosedDict" [] s1 with ⟨e | c, s2⟩
  · exact ⟨fun q => q.2 e s2 rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩
  · exact ⟨fun q => q.1 c s2 rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩
def shelfClose : M V := do
  let d ← sa "dict"
  if d = .none then return .none else thenClosed (do let _ ← call "self.sync"; tryX (do let d ← sa "dict"; quiet (call "close" [d])) ["AttributeError"] fun _ => return .none)
def ShelfCloseAt (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => (d = .none → y = (.ok .none, s)) ∧ (¬d = .none → ThenClosed (fun x => On (w.ask "self.sync" [] s) x fun _ s =>
  Tried (fun z => Sa s "dict" z fun d => Quiet (· = w.ask "close" [d] s) z) ["AttributeError"] x (fun _ s => x = (.ok .none, s)) fun v s => x = (.ok v, s)) w y)
theorem shelfClose_iff {w s y} : ShelfCloseAt w s y ↔ y = shelfClose w s := by
  unfold shelfClose; rw [bind_run]
  refine sa_iff fun _ => ?_
  rw [ite_run]
  exact if_iff Iff.rfl (thenClosed_iff fun _ => by simp only [bind_run, try_run]; exact on_iff fun _ _ => tried_iff (fun _ => sa_iff fun _ => quiet_iff fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
def shelfDel : M V := fun w s => onSome (s.attrs (cs "self.writeback")) (fun _ => quiet (call "self.close")) (return .none) w s
/-- Without the attribute writeback, which __init__ sets, nothing is closed. -/
def ShelfDelAt (w : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs "self.writeback")) (fun _ => Quiet (· = w.ask "self.close" [] s) y) (y = (.ok .none, s))
theorem shelfDel_iff {w s y} : ShelfDelAt w s y ↔ y = shelfDel w s := onSome_iff (fun _ => quiet_iff fun _ => Iff.rfl) Iff.rfl

/-! ### sync and reorganize (:176-189) -/
def resized : X := builtinX "RuntimeError" [] (cs "dictionary changed size during iteration")
/-- `for k, v in d.items()` for the dict d that is i, which had n pairs, from the pair on behind which there are still m - 1: before each step its size must be n. -/
def eachItem (p : String) (i : V) (n : Nat) (body : V × V → M V) : Nat → M V
  | 0 => do let l ← pairsD p i; if l.length = n then return .none else raise resized
  | m + 1 => do let l ← pairsD p i; if l.length = n then onSome l[n - (m + 1)]? (fun x => do let _ ← body x; eachItem p i n body m) (raise badShape) else raise resized
def EachItem (p : String) (i : V) (n : Nat) (Body : V × V → S → R V → Prop) (y : R V) : Nat → S → Prop
  | 0, s => PairsD p i s y fun l => (l.length = n → y = (.ok .none, s)) ∧ (¬l.length = n → y = (.error resized, s))
  | m + 1, s => PairsD p i s y fun l => (l.length = n → (∀ a x b, l = a ++ x :: b → a.length = n - (m + 1) → Got (Body x s) y fun _ s => EachItem p i n Body y m s) ∧ (l.length ≤ n - (m + 1) → y = (.error badShape, s))) ∧ (¬l.length = n → y = (.error resized, s))
theorem at_iff {α : Type} {l : List α} {n : Nat} {P : α → Prop} {Q : Prop} : ((∀ a x b, l = a ++ x :: b → a.length = n → P x) ∧ (l.length ≤ n → Q)) ↔ OnSome l[n]? P Q := by
  constructor
  · intro ⟨h, k⟩
    refine ⟨fun x e => ?_, fun e => k (List.getElem?_eq_none_iff.1 e)⟩
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    exact h (l.take n) x (l.drop (n + 1)) (by rw [← e, ← List.drop_eq_getElem_cons lt, List.take_append_drop]) (by rw [List.length_take]; omega)
  · intro ⟨h, k⟩
    exact ⟨fun a x b e q => h x (by rw [e, ← q]; simp), fun q => k (List.getElem?_eq_none_iff.2 q)⟩
theorem eachItem_iff {p i n Body body w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ∀ m s, EachItem p i n Body y m s ↔ y = eachItem p i n body m w s
  | 0, s => by unfold EachItem eachItem; rw [bind_run]; exact pairsD_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  | m + 1, s => by
    unfold EachItem eachItem; rw [bind_run]
    refine pairsD_iff fun _ => ?_
    rw [ite_run]
    exact if_iff (at_iff.trans (onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => h _ _ _) fun _ s => eachItem_iff h m s) Iff.rfl)) Iff.rfl
def flush : M V := do
  set "self.writeback" (.bool false)
  let _ ← sa "cache"
  let i ← whichM "self.cache"
  let l ← pairsD "self.cache" i
  let _ ← eachItem "self.cache" i l.length (fun x => call "self.__setitem__" [x.1, x.2]) l.length
  puts [(cs "self.writeback", .bool true), (cs "self.cache", dictV []), (cs "the dict self.cache", cls "a new dict")]
  return .none
/-- writeback is False while the pairs of the cache are written, and stays so after an exception. At the end it is True and the cache is a new empty dict. -/
def Flush (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = s.put [(cs "self.writeback", .bool false)] → Sa s1 "cache" y fun _ => PairsD "self.cache" (whichD "self.cache" s1) s1 y fun l =>
  Got (fun x => EachItem "self.cache" (whichD "self.cache" s1) l.length (fun x s z => z = w.ask "self.__setitem__" [x.1, x.2] s) x l.length s1) y fun _ s => y = (.ok .none, s.put [(cs "self.writeback", .bool true), (cs "self.cache", dictV []), (cs "the dict self.cache", cls "a new dict")])
theorem flush_iff {w s y} : Flush w s y ↔ y = flush w s := by
  unfold Flush flush; simp only [bind_run, set_run, then_ok, forall_eq, which_run]
  exact sa_iff fun _ => pairsD_iff fun _ => got_iff (fun _ => eachItem_iff (body := fun x => call "self.__setitem__" [x.1, x.2]) (fun _ _ _ => Iff.rfl) _ _) fun _ _ => Iff.rfl
/-- `if hasattr(self.dict, f): self.dict.f()` -/
def ifHas (f : String) : M V := do
  let d ← sa "dict"
  let b ← call "hasattr" [d, st f]
  ifV b (do let d ← sa "dict"; quiet (call f [d])) (return .none)
def IfHas (f : String) (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => On (w.ask "hasattr" [d, st f] s) y fun b s => IfV b w s y (fun s => Sa s "dict" y fun d => Quiet (· = w.ask f [d] s) y) fun s => y = (.ok .none, s)
theorem ifHas_iff {f w s y} : IfHas f w s y ↔ y = ifHas f w s := by unfold ifHas; simp only [bind_run]; exact sa_iff fun _ => on_iff fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact sa_iff fun _ => quiet_iff fun _ => Iff.rfl) fun _ => Iff.rfl
def shelfSync : M V := do
  let b ← sa "writeback"
  let _ ← ifV b (do let c ← sa "cache"; ifV c flush (return .none)) (return .none)
  ifHas "sync"
def ShelfSyncAt (w : World) (s : S) (y : R V) : Prop := Sa s "writeback" y fun b => Got (fun x => IfV b w s x (fun s => Sa s "cache" x fun c => IfV c w s x (Flush w · x) fun s => x = (.ok .none, s)) fun s => x = (.ok .none, s)) y fun _ s => IfHas "sync" w s y
theorem shelfSync_iff {w s y} : ShelfSyncAt w s y ↔ y = shelfSync w s := by
  unfold shelfSync; simp only [bind_run]
  exact sa_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact sa_iff fun _ => ifV_iff (fun _ => flush_iff) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => ifHas_iff
def reorganize : M V := do let _ ← call "self.sync"; ifHas "reorganize"
def ReorganizeAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.sync" [] s) y fun _ s => IfHas "reorganize" w s y
theorem reorganize_iff {w s y} : ReorganizeAt w s y ↔ y = reorganize w s := by unfold reorganize; rw [bind_run]; exact on_iff fun _ _ => ifHas_iff

/-! ### BsdDbShelf (:192-228) -/
/-- `(key, value) = self.dict.f(..)`, then the key as a text and the value from its bytes -/
def record (f : String) (args : List V) : M V := do
  let d ← sa "dict"
  let q ← call f (d :: args)
  let p ← unpack2 q
  let k ← decodeK p.1
  let g ← sa "deserializer"
  let v ← callK g [p.2] []
  return Dt.tupleV [k, v]
def RecordAt (f : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := Sa s "dict" y fun d => On (w.ask f (d :: args) s) y fun q s => Unpack2 q w s y fun k v s => Got (DecodeK k w s) y fun k s => Sa s "deserializer" y fun g => Got (CallK g [v] [] w s) y fun v s => y = (.ok (Dt.tupleV [k, v]), s)
theorem record_iff {f a w s y} : RecordAt f a w s y ↔ y = record f a w s := by
  unfold record; simp only [bind_run]; exact sa_iff fun _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => decodeK_iff) fun _ _ => sa_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => Iff.rfl

/-! ### DbfilenameShelf and open (:231-266) -/
def fileInit (name flag p wb ser de : V) : M V := do let d ← call "dbm.open" [name, flag]; shelfInit d p wb (st "utf-8") ser de
/-- All of Shelf.__init__ over what dbm.open gives; the encoding of the keys is left out, and so utf-8. -/
def FileInitAt (name flag p wb ser de : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dbm.open" [name, flag] s) y fun d s => ShelfInitAt d p wb (st "utf-8") ser de w s y
theorem fileInit_iff {n f p b r d w s y} : FileInitAt n f p b r d w s y ↔ y = fileInit n f p b r d w s := by unfold fileInit; rw [bind_run]; exact on_iff fun _ _ => shelfInit_iff
def shelfClear : M V := do
  let _ ← sa "cache"
  let i ← whichM "self.cache"
  let _ ← pairsD "self.cache" i
  let _ ← writeD "self.cache" i []
  let d ← sa "dict"
  quiet (call "clear" [d])
/-- The cache is emptied and stays the same dict; then self.dict is. -/
def ShelfClearAt (w : World) (s : S) (y : R V) : Prop := Sa s "cache" y fun _ => PairsD "self.cache" (whichD "self.cache" s) s y fun _ => ∀ s1, s1 = s.put [(cs "self.cache", dictV [])] → Sa s1 "dict" y fun d => Quiet (· = w.ask "clear" [d] s1) y
theorem shelfClear_iff {w s y} : ShelfClearAt w s y ↔ y = shelfClear w s := by
  unfold shelfClear; simp only [bind_run, which_run, then_ok]
  refine sa_iff fun _ => pairsD_iff fun _ => ?_
  rw [show writeD "self.cache" (whichD "self.cache" s) [] w s = (.ok .none, s.put [(cs "self.cache", dictV [])]) by unfold writeD placeD; rw [if_pos rfl], then_ok]
  simp only [forall_eq]; exact sa_iff fun _ => quiet_iff fun _ => Iff.rfl
def openShelf (name flag p wb ser de : V) : M V := call "DbfilenameShelf" [name, flag, p, wb] [(cs "serializer", ser), (cs "deserializer", de)]
def OpenShelfAt (name flag p wb ser de : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "DbfilenameShelf" [name, flag, p, wb] s [(cs "serializer", ser), (cs "deserializer", de)]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
