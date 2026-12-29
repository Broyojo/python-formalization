import PyLean.TextLibs.Im.Dates
import PyLean.TextLibs.Xs.DocWrong

/-! The laws of the helpers of Lib/imaplib.py for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- A left out depth is 0. -/
def ParenLaw (p : V → O → M V) : Prop := ∀ d x n, Arg x (.int 0) n → ∀ w s, ParenAt d n w s (p d x w s)
def parenA (d : V) (x : O) : M V := parenDepth d (dflt x (.int 0))
/-- The body is constant: the argument itself, whatever it is; nothing is asked and nothing changes. -/
def SameLaw (p : V → M V) : Prop := ∀ arg w s, p arg w s = (.ok arg, s)
def AuthInitLaw (p : V → M V) : Prop := ∀ m w s, AuthInitAt m s (p m w s)
/-- With a bound n for the turns of the loops: the law for each n, and that a greater one changes nothing when n is enough -/
def L1n (At : Nat → V → World → S → R V → Prop) (p : Nat → V → M V) : Prop := (∀ n, L1 (At n) (p n)) ∧ ∀ v, Settled fun n => p n v
def QuoteHere : Prop := ParenLaw parenA ∧ SameLaw same ∧ SameLaw same ∧ L1 SetQuoteAt setQuote ∧ L1 FetchPartsAt fetchParts ∧ L1 QuoteAt quote ∧ L1 AstringAt astring ∧ L1 ListMailboxAt listMailbox
theorem quoteHere : QuoteHere := ⟨fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact paren_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => setQuote_iff.2 rfl, fun _ _ _ => fetchParts_iff.2 rfl, fun _ _ _ => quote_iff.2 rfl, fun _ _ _ => astring_iff.2 rfl, fun _ _ _ => listMailbox_iff.2 rfl⟩
def AuthHere : Prop := AuthInitLaw authInit ∧ L1 AuthProcessAt authProcess ∧ L1n AuthEncodeAt authEncode ∧ L1 AuthDecodeAt authDecode
theorem authHere : AuthHere := ⟨fun _ _ _ => rfl, fun _ _ _ => authProcess_iff.2 rfl, ⟨fun _ _ _ _ => authEncode_iff.2 rfl, authEncode_settled⟩, fun _ _ _ => authDecode_iff.2 rfl⟩
def DatesHere : Prop := L1 InternaldateAt internaldate ∧ L1 Int2APAt int2AP ∧ L1 ParseFlagsAt parseFlags ∧ L1n Time2InternaldateAt time2Internaldate ∧ L1 ModuleGetattrAt moduleGetattr
theorem datesHere : DatesHere := ⟨fun _ _ _ => internaldate_iff.2 rfl, fun _ _ _ => int2AP_iff.2 rfl, fun _ _ _ => parseFlags_iff.2 rfl, ⟨fun _ _ _ _ => time2Internaldate_iff.2 rfl, time2Internaldate_settled⟩, fun _ _ _ => moduleGetattr_iff.2 rfl⟩

def b8 (t : String) : V := bytesV (cs t)
def enc8 (e : String) : S := have_ [("self._encoding", st e)]

/-! ### _paren_depth -/
theorem paren_wrong {p : V → O → M V} (v x) (d : look [] (p v x (tell []) e0) ≠ look [] (parenA v x (tell []) e0)) : ¬ParenLaw p := fun L => law_wrong (fun _ _ _ => paren_iff) [] _ _ d (L v x _ (arg_iff.2 rfl) _ _)
theorem paren_wrong1 : ¬ParenLaw (fun d x => parenDepth d (dflt x (.int 1))) := paren_wrong (b8 "(") none (by decide +kernel)
/-- Parentheses in quoted strings count. -/
theorem paren_wrong2 : ¬ParenLaw (fun d x => do let t ← octets d; minus (← addM (dflt x (.int 0)) (.int (t.count 40))) (t.count 41)) := paren_wrong (b8 "\"(\"") none (by decide +kernel)
/-- A given depth is dropped. -/
theorem paren_wrong3 : ¬ParenLaw (fun d _ => parenA d none) := paren_wrong (b8 "(") (some (.int 2)) (by decide +kernel)
/-- A quote behind a backslash ends the string. -/
theorem paren_wrong4 : ¬ParenLaw (fun d x => match rawOf d with | some t => parenA (bytesV (t.filter (· != 92))) x | none => parenA d x) := paren_wrong (b8 "\"\\\"(\"") none (by decide +kernel)
/-- A text is taken as well. -/
theorem paren_wrong5 : ¬ParenLaw (fun d x => match textOf d with | some t => parenA (bytesV t) x | none => parenA d x) := paren_wrong (st "(") none (by decide +kernel)

/-! ### _atom and _sequence_set -/
theorem same_wrong1 : ¬SameLaw (fun _ => return .none) := fun L => absurd (congrArg (look []) (L (st "a") (tell []) e0)) (by decide +kernel)
theorem same_wrong2 : ¬SameLaw asBytes := fun L => absurd (congrArg (look []) (L (st "a") (tell []) (enc8 "ascii"))) (by decide +kernel)
theorem same_wrong3 : ¬SameLaw (fun a => method "strip" a []) := fun L => absurd (congrArg (look []) (L (.obj 1) (tell []) e0)) (by decide +kernel)

/-! ### _set_quote and _fetch_parts -/
theorem setQuote_wrong {p : V → M V} (v) (d : look [] (p v (tell []) e0) ≠ look [] (setQuote v (tell []) e0)) : ¬L1 SetQuoteAt p := no1 setQuote_iff v [] _ _ d
theorem setQuote_wrong1 : ¬L1 SetQuoteAt inParens := setQuote_wrong (st "(a)") (by decide +kernel)
/-- Only the beginning is looked at. -/
theorem setQuote_wrong2 : ¬L1 SetQuoteAt (fun a => do ifV a (do ifV (← cmpM .eq (← endOf a false) (st "(")) (return a) (inParens a)) (inParens a)) := setQuote_wrong (st "(a") (by decide +kernel)
/-- An empty text stays empty. -/
theorem setQuote_wrong3 : ¬L1 SetQuoteAt (fun a => do ifV a (setQuote a) (return a)) := setQuote_wrong (st "") (by decide +kernel)
/-- An empty text is an IndexError. -/
theorem setQuote_wrong4 : ¬L1 SetQuoteAt (fun a => do let _ ← endOf a false; setQuote a) := setQuote_wrong (st "") (by decide +kernel)
theorem parts_wrong {p : V → M V} (v) (d : look [] (p v (tell [okS "r"]) e0) ≠ look [] (fetchParts v (tell [okS "r"]) e0)) : ¬L1 FetchPartsAt p := no1 fetchParts_iff v [] _ _ d
/-- The macros are only known in capitals. -/
theorem parts_wrong1 : ¬L1 FetchPartsAt (fun a => do ifV (← anyEq a [st "ALL", st "FULL", st "FAST"]) (return a) (call "self._set_quote" [a])) := parts_wrong (st "all") (by decide +kernel)
/-- The macro is given in capitals. -/
theorem parts_wrong2 : ¬L1 FetchPartsAt (fun a => do let u ← upperM a; ifV (← anyEq u [st "ALL", st "FULL", st "FAST"]) (return u) (call "self._set_quote" [a])) := parts_wrong (st "all") (by decide +kernel)
/-- FULL is missing. -/
theorem parts_wrong3 : ¬L1 FetchPartsAt (fun a => do ifV (← anyEq (← upperM a) [st "ALL", st "FAST"]) (return a) (call "self._set_quote" [a])) := parts_wrong (st "FULL") (by decide +kernel)
/-- What is no macro is left as it is. -/
theorem parts_wrong4 : ¬L1 FetchPartsAt same := parts_wrong (st "FLAGS") (by decide +kernel)

/-! ### _quote, _astring and _list_mailbox -/
theorem quote_wrong {p : V → M V} (v s) (d : look [] (p v (tell []) s) ≠ look [] (quote v (tell []) s)) : ¬L1 QuoteAt p := no1 quote_iff v [] _ _ d
/-- The quotes first, then the backslashes, those of the quotes too -/
theorem quote_wrong1 : ¬L1 QuoteAt (fun a => do let a ← slashed 92 (← slashed 34 (← asBytes a)); addM (← addM (bytesV [34]) a) (bytesV [34])) := quote_wrong (b8 "\"") e0 (by decide +kernel)
theorem quote_wrong2 : ¬L1 QuoteAt (fun a => do let a ← slashed 34 (← asBytes a); addM (← addM (bytesV [34]) a) (bytesV [34])) := quote_wrong (b8 "\\") e0 (by decide +kernel)
/-- Always in ascii -/
theorem quote_wrong3 : ¬L1 QuoteAt (fun a w s => quote a w { s with attrs := fun n => if n = cs "self._encoding" then some (st "ascii") else s.attrs n }) := quote_wrong (.str [233]) (enc8 "utf-8") (by decide +kernel)
/-- The quotes around are left out. -/
theorem quote_wrong4 : ¬L1 QuoteAt (fun a => do slashed 34 (← slashed 92 (← asBytes a))) := quote_wrong (b8 "a") e0 (by decide +kernel)
theorem astring_wrong {p : V → M V} (v) (d : look [] (p v (tell [okS "q"]) e0) ≠ look [] (astring v (tell [okS "q"]) e0)) : ¬L1 AstringAt p := no1 astring_iff v [] _ _ d
theorem astring_wrong1 : ¬L1 AstringAt listMailbox := astring_wrong (b8 "a*") (by decide +kernel)
/-- An empty name is sent as nothing. -/
theorem astring_wrong2 : ¬L1 AstringAt (fun a => do ifV a (astring a) (return a)) := astring_wrong (b8 "") (by decide +kernel)
/-- What is quoted already is quoted again. -/
theorem astring_wrong3 : ¬L1 AstringAt (fun a => do let a ← asBytes a; if (← octets a).any noAstring = true then call "self._quote" [a] else astring a) := astring_wrong (b8 "\"a\"") (by decide +kernel)
/-- A quote at each end is enough. -/
theorem astring_wrong4 : ¬L1 AstringAt (fun a => do let t ← octets a; if t.head? = some 34 ∧ t.getLast? = some 34 then return a else astring a) := astring_wrong (b8 "\"a\"b\"") (by decide +kernel)
/-- 127 needs no quotes. -/
theorem astring_wrong5 : ¬L1 AstringAt (fun a => asIs (fun c => noAstring c && c != 127) a) := astring_wrong (bytesV [127]) (by decide +kernel)
theorem list_wrong {p : V → M V} (v) (d : look [] (p v (tell [okS "q"]) e0) ≠ look [] (listMailbox v (tell [okS "q"]) e0)) : ¬L1 ListMailboxAt p := no1 listMailbox_iff v [] _ _ d
theorem list_wrong1 : ¬L1 ListMailboxAt astring := list_wrong (b8 "%") (by decide +kernel)
theorem list_wrong2 : ¬L1 ListMailboxAt (fun a => do ifV a (listMailbox a) (return a)) := list_wrong (b8 "") (by decide +kernel)
theorem list_wrong3 : ¬L1 ListMailboxAt (fun a => do let a ← asBytes a; if (← octets a).any noList = true then call "self._quote" [a] else listMailbox a) := list_wrong (b8 "\"a\"") (by decide +kernel)
/-- Bytes of 128 and more need no quotes. -/
theorem list_wrong4 : ¬L1 ListMailboxAt (fun a => asIs (fun c => noList c && c < 128) a) := list_wrong (bytesV [200]) (by decide +kernel)

/-! ### _Authenticator -/
theorem authInit_wrong {p : V → M V} (s) (d : look ["self.mech", "self.mechinst"] (p (.obj 1) (tell []) s) ≠ look ["self.mech", "self.mechinst"] (authInit (.obj 1) (tell []) s)) : ¬AuthInitLaw p := fun L => off ["self.mech", "self.mechinst"] (L (.obj 1) (tell []) s) d
theorem authInit_wrong1 : ¬AuthInitLaw (fun m => do set "self.mechinst" m; return .none) := authInit_wrong e0 (by decide +kernel)
theorem authInit_wrong2 : ¬AuthInitLaw (fun m => do set "self.mech" m; return m) := authInit_wrong e0 (by decide +kernel)
/-- One that is there is kept. -/
theorem authInit_wrong3 : ¬AuthInitLaw (fun m w s => if (s.attrs (cs "self.mech")).isSome = true then (.ok .none, s) else authInit m w s) := authInit_wrong (have_ [("self.mech", .obj 7)]) (by decide +kernel)
def mechS : S := have_ [("self.mech", .obj 1)]
theorem process_wrong {p : V → M V} (l) (d : look [] (p (b8 "YQ==") (tell l) mechS) ≠ look [] (authProcess (b8 "YQ==") (tell l) mechS)) : ¬L1 AuthProcessAt p := no1 authProcess_iff _ [] _ _ d
/-- Without an answer the conversation goes on with an empty line. -/
theorem process_wrong1 : ¬L1 AuthProcessAt (fun d => do let r ← applyV (← ownA "self.mech" "_Authenticator") [← call "self.decode" [d]]; if r = .none then return bytesV [] else call "self.encode" [r]) := process_wrong [.ok (b8 "a"), .ok .none] (by decide +kernel)
/-- Each false answer ends the conversation. -/
theorem process_wrong2 : ¬L1 AuthProcessAt (fun d => do let r ← applyV (← ownA "self.mech" "_Authenticator") [← call "self.decode" [d]]; ifV r (call "self.encode" [r]) (return bytesV [42])) := process_wrong [.ok (b8 "a"), .ok (b8 ""), .ok (b8 "")] (by decide +kernel)
/-- The function gets what the server sent, not decoded. -/
theorem process_wrong3 : ¬L1 AuthProcessAt (fun d => do let r ← applyV (← ownA "self.mech" "_Authenticator") [d]; if r = .none then return bytesV [42] else call "self.encode" [r]) := process_wrong [.ok (b8 "a")] (by decide +kernel)
/-- An exception of the function ends the conversation. -/
theorem process_wrong4 : ¬L1 AuthProcessAt (fun d => tryX (authProcess d) ["Exception"] fun _ => return bytesV [42]) := process_wrong [.ok (b8 "a"), boom] (by decide +kernel)
theorem encode_wrong {p : Nat → V → M V} (v l) (d : look [] (p 9 v (tell l) e0) ≠ look [] (authEncode 9 v (tell l) e0)) : ¬L1n AuthEncodeAt p := fun L => no1 (At := AuthEncodeAt 9) (m := authEncode 9) authEncode_iff v [] _ _ d (L.1 9)
/-- All in one piece -/
theorem encode_wrong1 : ¬L1n AuthEncodeAt (fun _ i => do let i ← isA (isStr i) i (cls "str") (utf8Of i) (return i); ifV i (addPiece (bytesV []) i) (return bytesV [])) := encode_wrong (bytesV (List.replicate 49 97)) [.ok (b8 "x\n"), .ok (b8 "y\n")] (by decide +kernel)
/-- The line feeds stay. -/
theorem encode_wrong2 : ¬L1n AuthEncodeAt (fun _ i => do let i ← isA (isStr i) i (cls "str") (utf8Of i) (return i); ifV i (call "binascii.b2a_base64" [i]) (return bytesV [])) := encode_wrong (b8 "a") [.ok (b8 "YQ==\n")] (by decide +kernel)
/-- A text has to be ascii. -/
theorem encode_wrong3 : ¬L1n AuthEncodeAt (fun n i => do let i ← (match textOf i with | some t => toAscii t | none => return i : M V); authEncode n i) := encode_wrong (.str [233]) [.ok (b8 "x\n")] (by decide +kernel)
/-- The length is asked first, so that None is a TypeError. -/
theorem encode_wrong4 : ¬L1n AuthEncodeAt (fun n i => do if i = .none then let _ ← lenM i; authEncode n i else authEncode n i) := encode_wrong .none [] (by decide +kernel)
theorem decode_wrong {p : V → M V} (v l) (d : look [] (p v (tell l) e0) ≠ look [] (authDecode v (tell l) e0)) : ¬L1 AuthDecodeAt p := no1 authDecode_iff v [] _ _ d
theorem decode_wrong1 : ¬L1 AuthDecodeAt (fun i => call "binascii.a2b_base64" [i]) := decode_wrong (b8 "") [] (by decide +kernel)
theorem decode_wrong2 : ¬L1 AuthDecodeAt (fun i => ifV i (authDecode i) (return i)) := decode_wrong .none [] (by decide +kernel)
theorem decode_wrong3 : ¬L1 AuthDecodeAt (fun i => tryX (authDecode i) ["ValueError"] fun _ => return bytesV []) := decode_wrong (b8 "a") [boom] (by decide +kernel)

/-! ### Internaldate2tuple -/
def aDate (z : String) : V := b8 ("1 (INTERNALDATE \"17-Jul-1996 02:44:25 " ++ z ++ "\")")
theorem date_wrong {p : V → M V} (v) (d : look [] (p v (tell [.ok (.int 9000)]) e0) ≠ look [] (internaldate v (tell [.ok (.int 9000)]) e0)) : ¬L1 InternaldateAt p := no1 internaldate_iff v [] _ _ d
/-- The body with another end -/
def dateBy (f : T → Option Stamp) (bad : Stamp → M V) (k : Stamp → Nat → M V) (v : V) : M V := do match f (← octets v) with | none => return .none | some x => match monthNames.idxOf? [x.m1, x.m2, x.m3] with | none => bad x | some i => k x i
/-- The offset is added. -/
theorem date_wrong1 : ¬L1 InternaldateAt (dateBy (lastAt readStamp) (fun x => raise (monthErr [x.m1, x.m2, x.m3])) fun x k => dated { x with z := 88 - x.z } k) := date_wrong (aDate "-0700") (by decide +kernel)
/-- The sign of the offset is not looked at. -/
theorem date_wrong2 : ¬L1 InternaldateAt (dateBy (lastAt readStamp) (fun x => raise (monthErr [x.m1, x.m2, x.m3])) fun x k => dated { x with z := 43 } k) := date_wrong (aDate "-0700") (by decide +kernel)
/-- A month that is none is a wrong format, so None. -/
theorem date_wrong3 : ¬L1 InternaldateAt (dateBy (lastAt readStamp) (fun _ => return .none) dated) := date_wrong (b8 "INTERNALDATE \"17-Foo-1996 02:44:25 +0000\"") (by decide +kernel)
/-- January is 0. -/
theorem date_wrong4 : ¬L1 InternaldateAt (dateBy (lastAt readStamp) (fun x => raise (monthErr [x.m1, x.m2, x.m3])) fun x k => dated x (k - 1)) := date_wrong (aDate "+0000") (by decide +kernel)
/-- Only at the head of the answer -/
theorem date_wrong5 : ¬L1 InternaldateAt (dateBy readStamp (fun x => raise (monthErr [x.m1, x.m2, x.m3])) dated) := date_wrong (aDate "+0000") (by decide +kernel)
/-- A text is a wrong format, so None. -/
theorem date_wrong6 : ¬L1 InternaldateAt (fun v => tryX (internaldate v) ["Exception"] fun _ => return .none) := date_wrong (st "a") (by decide +kernel)

/-! ### Int2AP -/
theorem ap_wrong {p : V → M V} (v) (d : look [] (p v (tell []) e0) ≠ look [] (int2AP v (tell []) e0)) : ¬L1 Int2APAt p := no1 int2AP_iff v [] _ _ d
theorem ap_wrong1 : ¬L1 Int2APAt (fun v => if v = .int 0 then return b8 "A" else int2AP v) := ap_wrong (.int 0) (by decide +kernel)
/-- The last digit comes first. -/
theorem ap_wrong2 : ¬L1 Int2APAt (fun v => do match rawOf (← int2AP v) with | some t => return bytesV t.reverse | none => raise badShape) := ap_wrong (.int 18) (by decide +kernel)
/-- A number below 0 has no letters. -/
theorem ap_wrong3 : ¬L1 Int2APAt (fun v => match numOf v with | some i => int2AP (.int i.toNat) | none => int2AP v) := ap_wrong (.int (-1)) (by decide +kernel)
/-- A text, not bytes -/
theorem ap_wrong4 : ¬L1 Int2APAt (fun v => do match rawOf (← int2AP v) with | some t => return .str t | none => raise badShape) := ap_wrong (.int 1) (by decide +kernel)

/-! ### ParseFlags -/
theorem flags_wrong {p : V → M V} (v) (d : look [] (p v (tell []) e0) ≠ look [] (parseFlags v (tell []) e0)) : ¬L1 ParseFlagsAt p := no1 parseFlags_iff v [] _ _ d
theorem flags_wrong1 : ¬L1 ParseFlagsAt (fun v => do let r ← parseFlags v; if r = Dt.tupleV [] then return .none else return r) := flags_wrong (b8 "") (by decide +kernel)
/-- Only at the head of the answer -/
theorem flags_wrong2 : ¬L1 ParseFlagsAt (fun v => do match flagsHere (← octets v) with | none => return Dt.tupleV [] | some f => return Dt.tupleV ((cutAt blankB (f.length + 1) f).map bytesV)) := flags_wrong (b8 "1 (FLAGS (a))") (by decide +kernel)
/-- White space is that of a text. -/
theorem flags_wrong3 : ¬L1 ParseFlagsAt (fun v => do match lastAt flagsHere (← octets v) with | none => return Dt.tupleV [] | some f => return Dt.tupleV ((cutAt UnicodeObj.isSpace (f.length + 1) f).map bytesV)) := flags_wrong (bytesV (cs "FLAGS (a" ++ (28 :: cs "b)"))) (by decide +kernel)
/-- Texts in the place of bytes -/
theorem flags_wrong4 : ¬L1 ParseFlagsAt (fun v => do match lastAt flagsHere (← octets v) with | none => return Dt.tupleV [] | some f => return Dt.tupleV ((cutAt blankB (f.length + 1) f).map .str)) := flags_wrong (b8 "FLAGS (a)") (by decide +kernel)
/-- A list -/
theorem flags_wrong5 : ¬L1 ParseFlagsAt (fun v => do match Dt.tupleOf (← parseFlags v) with | some l => return V.list l | none => raise badShape) := flags_wrong (b8 "FLAGS (a)") (by decide +kernel)

/-- For bytes, when timegm and localtime give something, so does Internaldate2tuple: "a time.struct_time tuple or None if the string has wrong format". -/
def MonthOrNone : Prop := ∀ (t : T) (w : World) (s : S), (∀ c s, ∃ v, (w.run c s).1 = .ok v) → ∃ v, (internaldate (bytesV t) w s).1 = .ok v
theorem monthOrNone_refuted : ¬MonthOrNone := fun h => by
  obtain ⟨v, e⟩ := h (cs "25 (INTERNALDATE \"01-Foo-2000 11:30:00 +0000\")") ⟨fun _ s => (.ok .none, s.attrs), fun _ _ => ([], none)⟩ e0 (fun _ _ => ⟨_, rfl⟩)
  have k : (match (internaldate (bytesV (cs "25 (INTERNALDATE \"01-Foo-2000 11:30:00 +0000\")")) ⟨fun _ s => (.ok .none, s.attrs), fun _ _ => ([], none)⟩ e0).1 with | .error e => e.is "KeyError" | .ok _ => false) = true := by decide +kernel
  rw [e] at k; exact Bool.false_ne_true k

/-! ### Time2Internaldate -/
def clocks : S := have_ [("time.daylight", .int 1), ("time.timezone", .int 18000), ("time.altzone", .int 14400)]
def nineT (dst : Int) : V := Dt.tupleV ([2024, 7, 2, 3, 4, 5, 1, 184, dst].map .int)
theorem time_wrong {p : Nat → V → M V} (v l) (d : look [] (p 9 v (tell l) clocks) ≠ look [] (time2Internaldate 9 v (tell l) clocks)) : ¬L1n Time2InternaldateAt p := fun L => no1 (At := Time2InternaldateAt 9) (m := time2Internaldate 9) time2Internaldate_iff v [] _ _ d (L.1 9)
/-- What the calls of a tuple give: the delta, the zone, the datetime, its month and the text -/
def made5 : List A := [.ok (.obj 11), .ok (.obj 12), .ok (.obj 13), .ok (.int 7), okS "t"]
/-- The two zones change places. -/
theorem time_wrong1 : ¬L1n Time2InternaldateAt (fun n v w s => time2Internaldate n v w { s with attrs := fun k => if k = cs "time.timezone" then s.attrs (cs "time.altzone") else if k = cs "time.altzone" then s.attrs (cs "time.timezone") else s.attrs k }) := time_wrong (nineT 0) made5 (by decide +kernel)
/-- -1 for the flag of summer time is taken as 0, and mktime is not asked. -/
theorem time_wrong2 : ¬L1n Time2InternaldateAt (fun n v => match Dt.tupleOf v with | some l => time2Internaldate n (Dt.tupleV (l.map fun x => if x = .int (-1) then .int 0 else x)) | none => time2Internaldate n v) := time_wrong (nineT (-1)) [] (by decide +kernel)
/-- The offset is always 0. -/
theorem time_wrong3 : ¬L1n Time2InternaldateAt (fun n v => relog "timedelta" (fun c => { c with kw := [(cs "seconds", .int 0)] }) (time2Internaldate n v)) := time_wrong (nineT 1) made5 (by decide +kernel)
/-- The number of the month is written, not its name. -/
theorem time_wrong4 : ¬L1n Time2InternaldateAt (fun n v => relog "strftime" (fun c => { c with args := [c.args.headD .none, st "\"%d-%m-%Y %H:%M:%S %z\""] }) (time2Internaldate n v)) := time_wrong (nineT 1) made5 (by decide +kernel)
/-- A text with a quote at its beginning is enough. -/
theorem time_wrong5 : ¬L1n Time2InternaldateAt (fun n v => match textOf v with | some (34 :: _) => return v | _ => time2Internaldate n v) := time_wrong (st "\"a") [] (by decide +kernel)
/-- An empty text is a ValueError. -/
theorem time_wrong6 : ¬L1n Time2InternaldateAt (fun n v => if v = st "" then raise unknownX else time2Internaldate n v) := time_wrong (st "") [] (by decide +kernel)
/-- A datetime without a zone is taken. -/
theorem time_wrong7 : ¬L1n Time2InternaldateAt (fun n v => tryX (time2Internaldate n v) ["ValueError"] fun _ => written v) := time_wrong (.obj 1) [.ok (.bool false), .ok (.bool false), .ok (.bool true), .ok .none] (by decide +kernel)

/-! ### __getattr__ of the module -/
theorem get_wrong {p : V → M V} (v l) (d : look [] (p v (tell l) (have_ [("__name__", st "imaplib")])) ≠ look [] (moduleGetattr v (tell l) (have_ [("__name__", st "imaplib")]))) : ¬L1 ModuleGetattrAt p := no1 moduleGetattr_iff v [] _ _ d
theorem get_wrong1 : ¬L1 ModuleGetattrAt (fun v => if v = st "__version__" then return st "2.60" else moduleGetattr v) := get_wrong (st "__version__") [] (by decide +kernel)
theorem get_wrong2 : ¬L1 ModuleGetattrAt (fun v => relog "_deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 21])] }) (moduleGetattr v)) := get_wrong (st "__version__") [] (by decide +kernel)
/-- Each name is answered. -/
theorem get_wrong3 : ¬L1 ModuleGetattrAt (fun _ => moduleGetattr (st "__version__")) := get_wrong (st "x") [] (by decide +kernel)
/-- An error of the warning is passed over. -/
theorem get_wrong4 : ¬L1 ModuleGetattrAt (fun v => tryX (moduleGetattr v) ["ValueError"] fun _ => return st "2.60") := get_wrong (st "__version__") [boom] (by decide +kernel)
/-- The name without quotes in the text of the error -/
theorem get_wrong5 : ¬L1 ModuleGetattrAt (fun v => if v = st "x" then raise (builtinX "AttributeError" [] (cs "module 'imaplib' has no attribute x")) else moduleGetattr v) := get_wrong (st "x") [] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
