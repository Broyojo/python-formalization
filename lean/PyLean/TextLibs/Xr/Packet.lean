import PyLean.TextLibs.Xr.Unm

/-! Lib/xmlrpc/client.py: getparser, dumps, loads (:879-1005) and gzip (:1015-1081), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def nameX (n : String) : X := builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))
/-- A global of the module, in the state under client.n -/
def glob (n : String) : M V := fun _ s => match s.attrs (cs ("client." ++ n)) with | some v => (.ok v, s) | none => (.error (nameX n), s)
def Glob {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (∀ v, s.attrs (cs ("client." ++ n)) = some v → K v) ∧ (s.attrs (cs ("client." ++ n)) = none → y = (.error (nameX n), s))
theorem glob_iff {β : Type} {n w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Glob s n y K ↔ y = Then (glob n w s) k := by
  unfold Glob glob
  cases s.attrs (cs ("client." ++ n)) with
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e => (by cases e; exact (h v).2 q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- `f(...)`: None, a number, a text or a container cannot be called; an object is. -/
def applyV (f : V) (args : List V) : M V := if known f = true then raise (typeX (cs "'" ++ (kindOf f ++ cs "' object is not callable"))) else call "call" (f :: args)
def ApplyAt (f : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := (known f = true → y = (.error (typeX (cs "'" ++ (kindOf f ++ cs "' object is not callable"))), s)) ∧ (¬known f = true → y = w.ask "call" (f :: args) s)
theorem apply_iff {f a w s y} : ApplyAt f a w s y ↔ y = applyV f a w s := by unfold applyV; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl

/-! ### getparser (:879-903) -/
def fastParser (mkdatetime mkbytes : V) : M V := do
  let target ← applyV (← glob "FastUnmarshaller") [.bool true, .bool false, mkbytes, mkdatetime, cls "Fault"]
  let parser ← applyV (← glob "FastParser") [target]
  return Dt.tupleV [parser, target]
def slowParser (use_datetime use_builtin_types : V) : M V := do
  let target ← call "Unmarshaller" [] [(cs "use_datetime", use_datetime), (cs "use_builtin_types", use_builtin_types)]
  ifV (← glob "FastParser") (do return Dt.tupleV [← applyV (← glob "FastParser") [target], target]) (do return Dt.tupleV [← call "ExpatParser" [target], target])
def getparser (use_datetime use_builtin_types : V) : M V := do
  ifV (← glob "FastParser") (do
    ifV (← glob "FastUnmarshaller")
      (ifV use_builtin_types (fastParser (cls "_datetime_type") (cls "base64.decodebytes")) (ifV use_datetime (fastParser (cls "_datetime_type") (cls "_binary")) (fastParser (cls "_datetime") (cls "_binary"))))
      (slowParser use_datetime use_builtin_types)) (slowParser use_datetime use_builtin_types)
def FastAt (mkdatetime mkbytes : V) (w : World) (y : R V) (s : S) : Prop := Glob s "FastUnmarshaller" y fun u => Got (ApplyAt u [.bool true, .bool false, mkbytes, mkdatetime, cls "Fault"] w s) y fun target s =>
  Glob s "FastParser" y fun p => Got (ApplyAt p [target] w s) y fun parser s => y = (.ok (Dt.tupleV [parser, target]), s)
def SlowAt (d b : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "Unmarshaller" [] s [(cs "use_datetime", d), (cs "use_builtin_types", b)]) y fun target s => Glob s "FastParser" y fun p =>
  IfV p w s y (fun s => Glob s "FastParser" y fun p => Got (ApplyAt p [target] w s) y fun parser s => y = (.ok (Dt.tupleV [parser, target]), s)) fun s => On (w.ask "ExpatParser" [target] s) y fun parser s => y = (.ok (Dt.tupleV [parser, target]), s)
/-- The pair of a parser and its target. With a true FastParser and a true FastUnmarshaller both are of these; else the target is an Unmarshaller, that gets the two arguments, and the parser a FastParser when this is true, else an ExpatParser. -/
def GetparserAt (d b : V) (w : World) (s : S) (y : R V) : Prop := Glob s "FastParser" y fun p => IfV p w s y (fun s => Glob s "FastUnmarshaller" y fun u => IfV u w s y
  (fun s => IfV b w s y (FastAt (cls "_datetime_type") (cls "base64.decodebytes") w y) fun s => IfV d w s y (FastAt (cls "_datetime_type") (cls "_binary") w y) (FastAt (cls "_datetime") (cls "_binary") w y)) (SlowAt d b w y)) (SlowAt d b w y)
theorem fast_iff {d b w y s} : FastAt d b w y s ↔ y = fastParser d b w s := by
  unfold fastParser; simp only [bind_run]
  exact glob_iff fun _ => got_iff (fun _ => apply_iff) fun _ _ => glob_iff fun _ => got_iff (fun _ => apply_iff) fun _ _ => Iff.rfl
theorem slow_iff {d b w y s} : SlowAt d b w y s ↔ y = slowParser d b w s := by
  unfold slowParser; simp only [bind_run]
  exact on_iff fun _ _ => glob_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact glob_iff fun _ => got_iff (fun _ => apply_iff) fun _ _ => Iff.rfl) fun _ => by simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl
theorem getparser_iff {d b w s y} : GetparserAt d b w s y ↔ y = getparser d b w s := by
  unfold getparser; rw [bind_run]
  exact glob_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact glob_iff fun _ => ifV_iff (fun _ => ifV_iff (fun _ => fast_iff) fun _ => ifV_iff (fun _ => fast_iff) fun _ => fast_iff) fun _ => slow_iff) fun _ => slow_iff

/-! ### dumps (:918-982) -/
def assertX (t : String) : X := builtinX "AssertionError" [] (cs t)
def wrapped (h : T) (data methodname methodresponse : V) : M V :=
  ifV methodname (do joinM [.str h, st "<methodCall>\n<methodName>", ← escape methodname, st "</methodName>\n", data, st "</methodCall>\n"])
    (ifV methodresponse (joinM [.str h, st "<methodResponse>\n", data, st "</methodResponse>\n"]) (return data))
def written (m params methodname methodresponse encoding : V) : M V := do
  let data ← method "dumps" m [params]
  ifM (← cmpM .eq encoding (st "utf-8")) (wrapped (cs "<?xml version='1.0'?>\n") data methodname methodresponse)
    (do wrapped (cs "<?xml version='1.0' encoding='" ++ ((← strM encoding) ++ cs "'?>\n")) data methodname methodresponse)
def marshalled (params methodname methodresponse encoding allow_none : V) : M V := do
  ifV (← glob "FastMarshaller") (do written (← applyV (← glob "FastMarshaller") [encoding]) params methodname methodresponse encoding)
    (do written (← call "Marshaller" [encoding, allow_none]) params methodname methodresponse encoding)
def packet (params methodname methodresponse encoding allow_none : V) : M V :=
  ifV encoding (marshalled params methodname methodresponse encoding allow_none) (marshalled params methodname methodresponse (st "utf-8") allow_none)
def singleton (params : V) (a : M V) : M V := match tupleOf params with
  | some l => if l.length = 1 then a else raise (assertX "response tuple must be a singleton")
  | none => do ifM (← cmpM .eq (← call "len" [params]) (.int 1)) a (raise (assertX "response tuple must be a singleton"))
def dumpsG (params methodname methodresponse encoding allow_none : V) : M V :=
  let go (r : V) := packet params methodname r encoding allow_none
  let tup := (tupleOf params).isSome
  isA tup params (Dt.tupleV [cls "tuple", cls "Fault"])
    (isA false params (cls "Fault") (go (.int 1)) (ifV methodresponse (isA tup params (cls "tuple") (singleton params (go methodresponse)) (go methodresponse)) (go methodresponse)))
    (raise (assertX "argument must be tuple or Fault instance"))
/-- With a true method name a methodCall, with the escaped name; else with a true methodresponse a methodResponse; else the data as it is, without a header -/
def WrappedAt (h : T) (data mn mr : V) (w : World) (y : R V) (s : S) : Prop :=
  IfV mn w s y (fun s => Got (EscapeAt mn w s) y fun n s => JoinAt [.str h, st "<methodCall>\n<methodName>", n, st "</methodName>\n", data, st "</methodCall>\n"] w s y)
    fun s => IfV mr w s y (fun s => JoinAt [.str h, st "<methodResponse>\n", data, st "</methodResponse>\n"] w s y) fun s => y = (.ok data, s)
/-- m gives the data; the header names an encoding that is not equal to 'utf-8'. -/
def WrittenAt (m params mn mr enc : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "dumps" m [params] [] w s) y fun data s => Got (CmpAt .eq enc (st "utf-8") w s) y fun r s =>
  IsTrue r w s y (WrappedAt (cs "<?xml version='1.0'?>\n") data mn mr w y) fun s => Str enc w s y fun e s => WrappedAt (cs "<?xml version='1.0' encoding='" ++ (e ++ cs "'?>\n")) data mn mr w y s
/-- A true FastMarshaller gets the encoding only, a Marshaller allow_none too. -/
def MarshalledAt (params mn mr enc allow : V) (w : World) (y : R V) (s : S) : Prop := Glob s "FastMarshaller" y fun f => IfV f w s y
  (fun s => Glob s "FastMarshaller" y fun f => Got (ApplyAt f [enc] w s) y fun m s => WrittenAt m params mn mr enc w s y) fun s => On (w.ask "Marshaller" [enc, allow] s) y fun m s => WrittenAt m params mn mr enc w s y
/-- A false encoding is 'utf-8'. -/
def PacketAt (params mn mr enc allow : V) (w : World) (y : R V) (s : S) : Prop := IfV enc w s y (MarshalledAt params mn mr enc allow w y) (MarshalledAt params mn mr (st "utf-8") allow w y)
def SingleAt (params : V) (w : World) (s : S) (y : R V) (A : S → Prop) : Prop := (∀ l, tupleOf params = some l → (l.length = 1 → A s) ∧ (¬l.length = 1 → y = (.error (assertX "response tuple must be a singleton"), s))) ∧
  (tupleOf params = none → On (w.ask "len" [params] s) y fun n s => Got (CmpAt .eq n (.int 1) w s) y fun r s => IsTrue r w s y A fun s => y = (.error (assertX "response tuple must be a singleton"), s))
/-- params is a tuple or a Fault. A Fault is a response, whatever methodresponse is; for a tuple a response has one value. -/
def DumpsGAt (params mn mr enc allow : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go (r : V) : S → Prop := PacketAt params mn r enc allow w y
  let tup := (tupleOf params).isSome
  IsA tup params (Dt.tupleV [cls "tuple", cls "Fault"]) w s y
    (fun s => IsA false params (cls "Fault") w s y (Go (.int 1)) fun s => IfV mr w s y (fun s => IsA tup params (cls "tuple") w s y (fun s => SingleAt params w s y (Go mr)) (Go mr)) (Go mr))
    fun s => y = (.error (assertX "argument must be tuple or Fault instance"), s)
theorem wrapped_iff {h data mn mr w y s} : WrappedAt h data mn mr w y s ↔ y = wrapped h data mn mr w s :=
  ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => escape_iff) fun _ _ => join_iff) fun _ => ifV_iff (fun _ => join_iff) fun _ => Iff.rfl
theorem written_iff {m p mn mr e w s y} : WrittenAt m p mn mr e w s y ↔ y = written m p mn mr e w s := by
  unfold written; simp only [bind_run]
  exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => wrapped_iff) fun _ => by simp only [bind_run]; exact str_iff fun _ _ => wrapped_iff
theorem marshalled_iff {p mn mr e a w y s} : MarshalledAt p mn mr e a w y s ↔ y = marshalled p mn mr e a w s := by
  unfold marshalled; simp only [bind_run]
  exact glob_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact glob_iff fun _ => got_iff (fun _ => apply_iff) fun _ _ => written_iff) fun _ => by simp only [bind_run]; exact on_iff fun _ _ => written_iff
theorem packet_iff {p mn mr e a w y s} : PacketAt p mn mr e a w y s ↔ y = packet p mn mr e a w s := ifV_iff (fun _ => marshalled_iff) fun _ => marshalled_iff
theorem single_iff {p w s y} {A : S → Prop} {a : M V} (h : ∀ s, A s ↔ y = a w s) : SingleAt p w s y A ↔ y = singleton p a w s := by
  unfold SingleAt singleton
  cases tupleOf p with
  | some l =>
    dsimp only; rw [ite_run]
    have z : ((l.length = 1 → A s) ∧ (¬l.length = 1 → y = (.error (assertX "response tuple must be a singleton"), s))) ↔ y = if l.length = 1 then a w s else (raise (assertX "response tuple must be a singleton") : M V) w s := if_iff (h s) Iff.rfl
    exact ⟨fun q => z.1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact z.2 q), fun e => by cases e⟩⟩
  | none =>
    dsimp only; rw [bind_run]
    refine Iff.trans (b := On (w.ask "len" [p] s) y fun n s => Got (CmpAt .eq n (.int 1) w s) y fun r s => IsTrue r w s y A fun s => y = (.error (assertX "response tuple must be a singleton"), s)) ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    exact on_iff fun _ _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff h fun _ => Iff.rfl
theorem dumpsG_iff {p mn mr e a w s y} : DumpsGAt p mn mr e a w s y ↔ y = dumpsG p mn mr e a w s := by
  unfold DumpsGAt dumpsG
  exact isA_iff (fun _ => isA_iff (fun _ => packet_iff) fun _ => ifV_iff (fun _ => isA_iff (fun _ => single_iff fun _ => packet_iff) fun _ => packet_iff) fun _ => packet_iff) fun _ => Iff.rfl

/-! ### loads (:993-1005) -/
def loads (data use_datetime use_builtin_types : V) : M V := do
  let (p, u) ← duoM (← call "getparser" [] [(cs "use_datetime", use_datetime), (cs "use_builtin_types", use_builtin_types)])
  let _ ← method "feed" p [data]
  let _ ← method "close" p []
  let a ← method "close" u []
  return Dt.tupleV [a, ← method "getmethodname" u []]
def LoadsAt (data d b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getparser" [] s [(cs "use_datetime", d), (cs "use_builtin_types", b)]) y fun g s => IsDuo g s y fun p u =>
  Got (Method "feed" p [data] [] w s) y fun _ s => Got (Method "close" p [] [] w s) y fun _ s => Got (Method "close" u [] [] w s) y fun a s => Got (Method "getmethodname" u [] [] w s) y fun n s => y = (.ok (Dt.tupleV [a, n]), s)
theorem loads_iff {v d b w s y} : LoadsAt v d b w s y ↔ y = loads v d b w s := by
  unfold loads; simp only [bind_run]
  exact on_iff fun _ _ => isDuo_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl

/-! ### gzip (:1015-1081) -/
def noImplX : X := builtinX "NotImplementedError" ["RuntimeError"]
def valueX (t : String) : X := builtinX "ValueError" [] (cs t)
def within (it : V) (m : M V) : M V := fun w s => closing it (m w s) w
theorem within_iff {it w s x} {P : R V → Prop} {m : M V} (h : ∀ z, P z ↔ z = m w s) : Closing it P w x ↔ x = within it m w s := closing_iff h
/-- `gzip.GzipFile`, looked up again in the global gzip, which a call before may have changed -/
def gzipFile : M V := do
  let g ← glob "gzip"
  if known g = true then raise (attrX g "GzipFile") else return .none
def GzipFileAt (s : S) (y : R V) : Prop := Glob s "gzip" y fun g => (known g = true → y = (.error (attrX g "GzipFile"), s)) ∧ (¬known g = true → y = (.ok .none, s))
theorem gzipFile_iff {w s y} : GzipFileAt s y ↔ y = gzipFile w s := by unfold gzipFile; rw [bind_run]; exact glob_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def gzipEncode (data : V) : M V := do
  ifV (← glob "gzip") (do
    let f ← call "BytesIO" []
    let _ ← gzipFile
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "wb"), (cs "fileobj", f), (cs "compresslevel", .int 1)]
    let gzf ← call "__enter__" [it]
    let _ ← within it (method "write" gzf [data])
    method "getvalue" f []) (raise noImplX)
def GzipEncodeAt (data : V) (w : World) (s : S) (y : R V) : Prop := Glob s "gzip" y fun g => IfV g w s y (fun s => On (w.ask "BytesIO" [] s) y fun f s => Got (GzipFileAt s) y fun _ s =>
  On (w.ask "gzip.GzipFile" [] s [(cs "mode", st "wb"), (cs "fileobj", f), (cs "compresslevel", .int 1)]) y fun it s => On (w.ask "__enter__" [it] s) y fun gzf s =>
  Got (Closing it (Method "write" gzf [data] [] w s) w) y fun _ s => Method "getvalue" f [] [] w s y) fun s => y = (.error noImplX, s)
theorem gzipEncode_iff {v w s y} : GzipEncodeAt v w s y ↔ y = gzipEncode v w s := by
  unfold gzipEncode; simp only [bind_run]
  exact glob_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => gzipFile_iff (w := w)) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => within_iff fun _ => method_iff) fun _ _ => method_iff) fun _ => Iff.rfl
/-- `v + 1`: of an int or bool; an object is asked. -/
def plusOne (v : V) : M V := match numOf v with | some i => return .int (i + 1) | none => call "+" [v, .int 1]
/-- `len(v)`: of bytes and a bytearray the number of bytes; anything else is asked. -/
def sizeM (v : V) : M V := match rawOf v with | some t => return .int t.length | none => call "len" [v]
def readSome (gzf max_decode : V) : M V := do ifM (← cmpM .lt max_decode (.int 0)) (method "read" gzf []) (do
  if known gzf = true then raise (attrX gzf "read") else method "read" gzf [← plusOne max_decode])
def gzipDecode (data max_decode : V) : M V := do
  ifV (← glob "gzip") (do
    let _ ← gzipFile
    let io ← call "BytesIO" [data]
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "rb"), (cs "fileobj", io)]
    let gzf ← call "__enter__" [it]
    let decoded ← within it (tryX (readSome gzf max_decode) ["OSError"] fun _ => raise (valueX "invalid data"))
    ifM (← cmpM .ge max_decode (.int 0)) (do ifM (← cmpM .gt (← sizeM decoded) max_decode) (raise (valueX "max gzipped payload length exceeded")) (return decoded)) (return decoded)) (raise noImplX)
def PlusOneAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → y = (.ok (.int (i + 1)), s)) ∧ (numOf v = none → y = w.ask "+" [v, .int 1] s)
def SizeAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, rawOf v = some t → y = (.ok (.int t.length), s)) ∧ (rawOf v = none → y = w.ask "len" [v] s)
/-- A negative limit reads all, another one byte more than the limit. -/
def ReadAt (gzf m : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .lt m (.int 0) w s) y fun r s => IsTrue r w s y (fun s => Method "read" gzf [] [] w s y) fun s =>
  (known gzf = true → y = (.error (attrX gzf "read"), s)) ∧ (¬known gzf = true → Got (PlusOneAt m w s) y fun n s => Method "read" gzf [n] [] w s y)
/-- An OSError of the reading is a ValueError; more bytes than the limit are one too. -/
def GzipDecodeAt (data m : V) (w : World) (s : S) (y : R V) : Prop := Glob s "gzip" y fun g => IfV g w s y (fun s => Got (GzipFileAt s) y fun _ s => On (w.ask "BytesIO" [data] s) y fun io s =>
  On (w.ask "gzip.GzipFile" [] s [(cs "mode", st "rb"), (cs "fileobj", io)]) y fun it s => On (w.ask "__enter__" [it] s) y fun gzf s =>
  Got (Closing it (fun z => Tried (ReadAt gzf m w s) ["OSError"] z (fun _ s => z = (.error (valueX "invalid data"), s)) fun v s => z = (.ok v, s)) w) y fun d s =>
  Got (CmpAt .ge m (.int 0) w s) y fun r s => IsTrue r w s y (fun s => Got (SizeAt d w s) y fun n s => Got (CmpAt .gt n m w s) y fun r s =>
    IsTrue r w s y (fun s => y = (.error (valueX "max gzipped payload length exceeded"), s)) fun s => y = (.ok d, s)) fun s => y = (.ok d, s)) fun s => y = (.error noImplX, s)
theorem plusOne_iff {v w s y} : PlusOneAt v w s y ↔ y = plusOne v w s := by
  refine (opt_iff (o := numOf v) (p := fun i => (.ok (.int (i + 1)), s)) (q := w.ask "+" [v, .int 1] s) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold plusOne; cases numOf v <;> rfl
theorem size_iff {v w s y} : SizeAt v w s y ↔ y = sizeM v w s := by
  refine (opt_iff (o := rawOf v) (p := fun t => (.ok (.int t.length), s)) (q := w.ask "len" [v] s) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold sizeM; cases rawOf v <;> rfl
theorem read_iff {g m w s y} : ReadAt g m w s y ↔ y = readSome g m w s := by
  unfold readSome; simp only [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (fun _ => method_iff) fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => plusOne_iff) fun _ _ => method_iff)
theorem gzipDecode_iff {v m w s y} : GzipDecodeAt v m w s y ↔ y = gzipDecode v m w s := by
  unfold gzipDecode; simp only [bind_run]
  exact glob_iff fun _ => ifV_iff (fun _ => by
    simp only [bind_run]
    exact got_iff (fun _ => gzipFile_iff (w := w)) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => within_iff fun _ => by rw [try_run]; exact tried_iff (fun _ => read_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun d _ =>
      got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (b := pure d) (fun _ => by simp only [bind_run]; exact got_iff (fun _ => size_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifM_iff (b := pure d) (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
def gz (n : String) : M V := ownA n "GzipDecodedResponse"
def responseInit (response : V) : M V := do
  ifV (← glob "gzip") (do
    let io ← call "BytesIO" [← method "read" response []]
    let _ ← putA "self.io" io
    let _ ← gzipFile
    let _ ← call "gzip.GzipFile.__init__" [cls "self"] [(cs "mode", st "rb"), (cs "fileobj", ← gz "self.io")]
    return .none) (raise noImplX)
/-- The whole response is read before anything is decoded. -/
def ResponseInitAt (response : V) (w : World) (s : S) (y : R V) : Prop := Glob s "gzip" y fun g => IfV g w s y (fun s => Got (Method "read" response [] [] w s) y fun d s => On (w.ask "BytesIO" [d] s) y fun io s =>
  Got (GzipFileAt (s.put [(cs "self.io", io)])) y fun _ s => Own s "self.io" "GzipDecodedResponse" y fun io => On (w.ask "gzip.GzipFile.__init__" [cls "self"] s [(cs "mode", st "rb"), (cs "fileobj", io)]) y fun _ s => y = (.ok .none, s)) fun s => y = (.error noImplX, s)
theorem responseInit_iff {r w s y} : ResponseInitAt r w s y ↔ y = responseInit r w s := by
  unfold responseInit; simp only [bind_run]
  refine glob_iff fun _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  refine got_iff (fun _ => method_iff) fun _ _ => on_iff fun io s => ?_
  rw [put_run, then_ok]
  exact got_iff (fun _ => gzipFile_iff (w := w)) fun _ _ => own_iff fun _ => on_iff fun _ _ => Iff.rfl
def superClose : M V := do
  let _ ← gzipFile
  call "gzip.GzipFile.close" [cls "self"]
def SuperCloseAt (w : World) (s : S) (y : R V) : Prop := Got (GzipFileAt s) y fun _ s => y = w.ask "gzip.GzipFile.close" [cls "self"] s
theorem superClose_iff {w s y} : SuperCloseAt w s y ↔ y = superClose w s := by unfold superClose; rw [bind_run]; exact got_iff (fun _ => gzipFile_iff (w := w)) fun _ _ => Iff.rfl
def responseClose : M V := fun w s => match superClose w s with
  | (r, s) => Then ((do method "close" (← gz "self.io") []) w s) fun _ s => match r with | .ok _ => (.ok .none, s) | .error e => (.error e, s)
/-- `self.io.close()` is called also when the close of GzipFile raises; then its exception goes on, unless the second close raises one. -/
def ResponseCloseAt (w : World) (s : S) (y : R V) : Prop := ∀ r s1, SuperCloseAt w s (r, s1) → Own s1 "self.io" "GzipDecodedResponse" y fun io =>
  Got (Method "close" io [] [] w s1) y fun _ s => (∀ v, r = .ok v → y = (.ok .none, s)) ∧ ∀ e, r = .error e → y = (.error e, s)
theorem responseClose_iff {w s y} : ResponseCloseAt w s y ↔ y = responseClose w s := by
  unfold ResponseCloseAt responseClose gz
  simp only [superClose_iff]
  rcases superClose w s with ⟨r, s1⟩
  dsimp only; rw [bind_run, then_then]
  refine Iff.trans ⟨fun q => q r s1 rfl, fun q _ _ e => by cases e; exact q⟩ ?_
  refine own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => ?_
  cases r with
  | ok v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ _ => q, fun _ e => by cases e⟩⟩
  | error e => exact ⟨fun q => q.2 e rfl, fun q => ⟨fun _ e => (by cases e), fun _ h => by cases h; exact q⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
