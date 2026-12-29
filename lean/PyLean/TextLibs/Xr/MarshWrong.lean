import PyLean.TextLibs.Xr.Marsh
import PyLean.TextLibs.Xr.ValuesWrong

/-! The laws of ExpatParser and Marshaller for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def L2 (At : V → V → World → S → R V → Prop) (p : V → V → M V) : Prop := ∀ v W w s, At v W w s (p v W w s)
theorem no2 {At : V → V → World → S → R V → Prop} {p m : V → V → M V} (h : ∀ {v W w s y}, At v W w s y ↔ y = m v W w s) (v W ns w s) (d : look ns (p v W w s) ≠ look ns (m v W w s)) : ¬L2 At p := fun L => law_wrong (fun _ _ _ => h) ns w s d (L v W w s)
/-- With a bound n for the depth and for the turns of a loop: the law for each n, and that a greater one changes nothing when n is enough -/
def Ln (At : Nat → V → V → World → S → R V → Prop) (p : Nat → V → V → M V) : Prop := (∀ n, L2 (At n) (p n)) ∧ ∀ v W, Settled fun n => p n v W
theorem noN {At : Nat → V → V → World → S → R V → Prop} {p m : Nat → V → V → M V} (h : ∀ {n v W w s y}, At n v W w s y ↔ y = m n v W w s) (n v W ns w s) (d : look ns (p n v W w s) ≠ look ns (m n v W w s)) : ¬Ln At p := fun L => no2 (At := At n) (m := m n) h v W ns w s d (L.1 n)
/-- A left out encoding is None, and a left out allow_none False. The memo is a new empty dict. -/
def MarshInitLaw (p : Option V → Option V → M V) : Prop := ∀ encoding allow e a, Arg encoding .none e → Arg allow (.bool false) a → ∀ w s, p encoding allow w s =
  (.ok .none, s.put [(cs "self.memo", .dict .nil), (cs "self.data", .none), (cs "self.encoding", e), (cs "self.allow_none", a)])
def marshInitA (encoding allow : Option V) : M V := marshInit (encoding.getD .none) (allow.getD (.bool false))
def UnicodeLaw (p : V → V → Option V → M V) : Prop := ∀ v W f w s, DumpUnicodeAt v W f w s (p v W f w s)
def arrayA (n : Nat) : V → V → M V := dumpArray (dumpM n) n
def structA (f : Option V) (n : Nat) (v W : V) : M V := dumpStruct (dumpM n) n v W f
def StructLaw (p : Option V → Nat → V → V → M V) : Prop := ∀ f, Ln (fun n v W => DumpStructAt (DumpAt n) n v W f) (p f)
def instanceA (n : Nat) : V → V → M V := dumpInstance (dumpM n) n
def DumpsLaw (p : Nat → V → M V) : Prop := (∀ n, L1 (DumpsAt n) (p n)) ∧ ∀ v, Settled fun n => p n v
def ExpatHere : Prop := L1 ExpatInitAt expatInit ∧ L1 ExpatFeedAt expatFeed ∧ L0 ExpatCloseAt expatClose
theorem expatHere : ExpatHere := ⟨fun _ _ _ => expatInit_iff.2 rfl, fun _ _ _ => expatFeed_iff.2 rfl, fun _ _ => expatClose_iff.2 rfl⟩
def MarshHere : Prop := MarshInitLaw marshInitA ∧ L2 (fun _ => DumpNilAt) (fun _ => dumpNil) ∧ L2 DumpBoolAt dumpBool ∧ L2 DumpLongAt dumpLong ∧ L2 DumpDoubleAt dumpDouble ∧ UnicodeLaw dumpUnicode ∧ L2 DumpBytesAt dumpBytes ∧ L2 DumpDatetimeAt dumpDatetime ∧
  Ln (fun n => DumpArrayAt (DumpAt n) n) arrayA ∧ StructLaw structA ∧ Ln (fun n => DumpInstanceAt (DumpAt n) n) instanceA ∧ Ln DumpAt dumpM ∧ DumpsLaw dumps
theorem marshInit_here : MarshInitLaw marshInitA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; rfl
theorem marshHere : MarshHere := ⟨marshInit_here, fun _ _ _ _ => dumpNil_iff.2 rfl, fun _ _ _ _ => dumpBool_iff.2 rfl, fun _ _ _ _ => dumpLong_iff.2 rfl, fun _ _ _ _ => dumpDouble_iff.2 rfl, fun _ _ _ _ _ => dumpUnicode_iff.2 rfl,
  fun _ _ _ _ => dumpBytes_iff.2 rfl, fun _ _ _ _ => dumpDatetime_iff.2 rfl,
  ⟨fun _ _ _ _ _ => (dumpArray_iff fun _ _ _ => dump_iff).2 rfl, fun _ _ => settled fun n => array_le (dump_le n)⟩,
  fun _ => ⟨fun _ _ _ _ _ => (dumpStruct_iff fun _ _ _ => dump_iff).2 rfl, fun _ _ => settled fun n => struct_le (dump_le n)⟩,
  ⟨fun _ _ _ _ _ => (dumpInstance_iff fun _ _ _ => dump_iff).2 rfl, fun _ _ => settled fun n => instance_le (dump_le n)⟩,
  ⟨fun _ _ _ _ _ => dump_iff.2 rfl, fun _ _ => settled fun n => dump_le n _ _⟩, ⟨fun _ _ _ _ => dumps_iff.2 rfl, fun v => settled fun n => dumps_le n v⟩⟩

/-! ### ExpatParser -/
def ew : World := tell [ok (.obj 1), ok (.obj 2), ok .none, ok (.obj 3), ok .none, ok (.obj 4), ok .none, ok .none]
def handlers (l : List (String × String)) (last : V → M V) (target : V) : M V := do
  let p ← call "expat.ParserCreate" [.none, .none]
  puts [(cs "self._parser", p), (cs "self._target", target)]
  let _ ← overList (fun x => match x with | .cons (.str a) (.cons (.str b) .nil) => do call "setattr" [p, .str a, ← call (String.ofList (b.map Char.ofNat)) [target]] | _ => return .none) (l.map fun x => V.list [st x.1, st x.2])
  let _ ← last target
  return .none
/-- The handlers for the start and the end are changed over. -/
theorem expatInit_wrong1 : ¬L1 ExpatInitAt (handlers [("StartElementHandler", ".end"), ("EndElementHandler", ".start"), ("CharacterDataHandler", ".data")] fun t => call "xml" [t, .none, .none]) := no1 expatInit_iff (.obj 9) [] ew (have_ []) (by decide +kernel)
/-- target.xml is not called. -/
theorem expatInit_wrong2 : ¬L1 ExpatInitAt (handlers [("StartElementHandler", ".start"), ("EndElementHandler", ".end"), ("CharacterDataHandler", ".data")] fun _ => return .none) := no1 expatInit_iff (.obj 9) [] ew (have_ []) (by decide +kernel)
theorem expatInit_wrong3 : ¬L1 ExpatInitAt (handlers [("StartElementHandler", ".start"), ("EndElementHandler", ".end"), ("CharacterDataHandler", ".data")] fun t => call "xml" [t, st "utf-8", .none]) := no1 expatInit_iff (.obj 9) [] ew (have_ []) (by decide +kernel)
theorem expatInit_wrong4 : ¬L1 ExpatInitAt (fun t => do let _ ← expatInit t; let _ ← delA "self._target" "ExpatParser"; return .none) := no1 expatInit_iff (.obj 9) ["self._target"] ew (have_ []) (by decide +kernel)
def es : S := have_ [("self._parser", .obj 1), ("self._target", .obj 2)]
theorem expatFeed_wrong1 : ¬L1 ExpatFeedAt (fun d => do let _ ← method "Parse" (← ownA "self._parser" "ExpatParser") [d, .bool true]; return .none) := no1 expatFeed_iff (st "a") [] (tell []) es (by decide +kernel)
theorem expatFeed_wrong2 : ¬L1 ExpatFeedAt (fun d => do method "Parse" (← ownA "self._parser" "ExpatParser") [d, .bool false]) := no1 expatFeed_iff (st "a") [] (tell [ok (.int 1)]) es (by decide +kernel)
/-- After close nothing is done. -/
theorem expatFeed_wrong3 : ¬L1 ExpatFeedAt (fun d w s => if (s.attrs (cs "self._parser")).isNone then (.ok .none, s) else expatFeed d w s) := no1 expatFeed_iff (st "a") [] (tell []) (have_ []) (by decide +kernel)
/-- The attributes are deleted after the end is told, so that they stay when that raises. -/
theorem expatClose_wrong1 : ¬L0 ExpatCloseAt (fun w s => match s.attrs (cs "self._parser") with
    | some p => (do let _ ← method "Parse" p [bytesV [], .bool true]; let _ ← delA "self._target" "ExpatParser"; let _ ← delA "self._parser" "ExpatParser"; return .none : M V) w s | none => (.ok .none, s)) :=
  no0 expatClose_iff ["self._parser"] (tell [err]) es (by decide +kernel)
theorem expatClose_wrong2 : ¬L0 ExpatCloseAt (fun w s => match s.attrs (cs "self._parser") with
    | some p => (do let _ ← delA "self._target" "ExpatParser"; let _ ← delA "self._parser" "ExpatParser"; let _ ← method "Parse" p [bytesV [], .bool false]; return .none : M V) w s | none => (.ok .none, s)) :=
  no0 expatClose_iff [] (tell []) es (by decide +kernel)
/-- A second close is an AttributeError. -/
theorem expatClose_wrong3 : ¬L0 ExpatCloseAt (do expatEnd (← ownA "self._parser" "ExpatParser")) := no0 expatClose_iff [] (tell []) (have_ []) (by decide +kernel)
theorem expatClose_wrong4 : ¬L0 ExpatCloseAt (fun w s => match s.attrs (cs "self._parser") with
    | some p => (do let _ ← delA "self._parser" "ExpatParser"; let _ ← method "Parse" p [bytesV [], .bool true]; return .none : M V) w s | none => (.ok .none, s)) := no0 expatClose_iff ["self._target"] (tell []) es (by decide +kernel)

/-! ### Marshaller -/
def slots : List String := ["self.memo", "self.data", "self.encoding", "self.allow_none"]
theorem marshInit_wrong {p : Option V → Option V → M V} (e a : Option V) (d : look slots (p e a (tell []) (have_ [])) ≠ look slots (marshInitA e a (tell []) (have_ []))) : ¬MarshInitLaw p :=
  fun L => off slots ((L e a _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _).trans (marshInit_here e a _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _).symm) d
theorem marshInit_wrong1 : ¬MarshInitLaw (fun e a => marshInit (e.getD .none) (a.getD (.bool true))) := marshInit_wrong none none (by decide +kernel)
theorem marshInit_wrong2 : ¬MarshInitLaw (fun e a => marshInit (e.getD (st "utf-8")) (a.getD (.bool false))) := marshInit_wrong none none (by decide +kernel)
theorem marshInit_wrong3 : ¬MarshInitLaw (fun e _ => marshInitA e none) := marshInit_wrong none (some (.bool true)) (by decide +kernel)
def mS (l : List (String × V) := []) : S := have_ (l ++ [("self.memo", .dict .nil), ("self.allow_none", .bool false), ("out", .nil)])
theorem dumpNil_wrong1 : ¬L2 (fun _ => DumpNilAt) (fun _ W => do let _ ← putM W (st "<value><nil/></value>"); return .none) := no2 (m := fun _ => dumpNil) dumpNil_iff .none outW ["out"] (tell []) (mS) (by decide +kernel)
/-- With a newline, as the other ones have it -/
theorem dumpNil_wrong2 : ¬L2 (fun _ => DumpNilAt) (fun _ W => do ifV (← ma "self.allow_none") (do let _ ← putM W (st "<value><nil/></value>\n"); return .none) (raise noNil)) := no2 (m := fun _ => dumpNil) dumpNil_iff .none outW ["out"] (tell []) (mS [("self.allow_none", .bool true)]) (by decide +kernel)
theorem dumpNil_wrong3 : ¬L2 (fun _ => DumpNilAt) (fun _ W => do if (← ma "self.allow_none") = .bool true then do let _ ← putM W (st "<value><nil/></value>"); return .none else raise noNil) :=
  no2 (m := fun _ => dumpNil) dumpNil_iff .none outW ["out"] (tell []) (mS [("self.allow_none", .int 1)]) (by decide +kernel)
theorem dumpBool_wrong1 : ¬L2 DumpBoolAt (fun v W => three W "<value><boolean>" "</boolean></value>\n" (return .str (match v with | .bool true => cs "True" | _ => cs "False"))) := no2 dumpBool_iff (.bool true) outW ["out"] (tell []) mS (by decide +kernel)
theorem dumpBool_wrong2 : ¬L2 DumpBoolAt (fun v W => three W "<value><boolean>" "</boolean></value>\n" (ifV v (return st "0") (return st "1"))) := no2 dumpBool_iff (.bool true) outW ["out"] (tell []) mS (by decide +kernel)
/-- The truth is asked before the first piece is written. -/
theorem dumpBool_wrong3 : ¬L2 DumpBoolAt (fun v W => do let b ← truthM v; three W "<value><boolean>" "</boolean></value>\n" (return if b then st "1" else st "0")) := no2 dumpBool_iff (.obj 1) outW ["out"] (tell [err]) mS (by decide +kernel)
def longBy (lo hi : Int) (v W : V) : M V := do ifM (← cmpM .gt v (.int hi)) (raise tooBig) (do ifM (← cmpM .lt v (.int lo)) (raise tooBig) (three W "<value><int>" "</int></value>\n" (intStr v)))
theorem dumpLong_wrong1 : ¬L2 DumpLongAt (longBy (-2147483648) 2147483648) := no2 dumpLong_iff (.int 2147483648) outW ["out"] (tell []) mS (by decide +kernel)
theorem dumpLong_wrong2 : ¬L2 DumpLongAt (longBy (-2147483647) 2147483647) := no2 dumpLong_iff (.int (-2147483648)) outW ["out"] (tell []) mS (by decide +kernel)
/-- No limit -/
theorem dumpLong_wrong3 : ¬L2 DumpLongAt (fun v W => three W "<value><int>" "</int></value>\n" (intStr v)) := no2 dumpLong_iff (.int 99999999999) outW ["out"] (tell []) mS (by decide +kernel)
/-- `str(value)`: True is written as such. -/
theorem dumpLong_wrong4 : ¬L2 DumpLongAt (fun v W => three W "<value><int>" "</int></value>\n" (do return .str (← strM v))) := no2 dumpLong_iff (.bool true) outW ["out"] (tell []) mS (by decide +kernel)
theorem dumpDouble_wrong1 : ¬L2 DumpDoubleAt (fun v W => three W "<value><double>" "</double></value>\n" (do return .str (← strM v))) := no2 dumpDouble_iff (.obj 1) outW ["out"] (tell [ok (st "1.0")]) mS (by decide +kernel)
theorem dumpDouble_wrong2 : ¬L2 DumpDoubleAt (fun v W => three W "<value><float>" "</float></value>\n" (do return .str (← reprM v))) := no2 dumpDouble_iff (.obj 1) outW ["out"] (tell [ok (st "1.0")]) mS (by decide +kernel)
/-- repr is asked before the first piece is written. -/
theorem dumpDouble_wrong3 : ¬L2 DumpDoubleAt (fun v W => do let t ← reprM v; three W "<value><double>" "</double></value>\n" (return .str t)) := no2 dumpDouble_iff (.obj 1) outW ["out"] (tell [err]) mS (by decide +kernel)
theorem unicode_wrong {p : V → V → Option V → M V} (v W f w s) (d : look ["out"] (p v W f w s) ≠ look ["out"] (dumpUnicode v W f w s)) : ¬UnicodeLaw p := fun L => law_wrong (fun _ _ _ => dumpUnicode_iff) _ w s d (L v W f w s)
theorem dumpUnicode_wrong1 : ¬UnicodeLaw (fun v W _ => dumpUnicode v W none) := unicode_wrong (st "a") outW (some (.obj 1)) (tell [ok (st "b")]) mS (by decide +kernel)
theorem dumpUnicode_wrong2 : ¬UnicodeLaw (fun v W _ => three W "<value><string>" "</string></value>\n" (return v)) := unicode_wrong (st "<") outW none (tell []) mS (by decide +kernel)
theorem dumpUnicode_wrong3 : ¬UnicodeLaw (fun v W f => three W "<value>" "</value>\n" (escapeBy f v)) := unicode_wrong (st "a") outW none (tell []) mS (by decide +kernel)
theorem dumpBytes_wrong1 : ¬L2 DumpBytesAt (fun v W => three W "<value><base64>\n" "</base64></value>\n" (call "base64.encodebytes" [v])) := no2 dumpBytes_iff (bytesV (cs "a")) outW ["out"] (tell [ok (bytesV (cs "YQ==\n"))]) mS (by decide +kernel)
theorem dumpBytes_wrong2 : ¬L2 DumpBytesAt (fun v W => three W "<value><base64>" "</base64></value>\n" (do asciiOf (← call "base64.encodebytes" [v]))) := no2 dumpBytes_iff (bytesV (cs "a")) outW ["out"] (tell [ok (bytesV (cs "YQ==\n"))]) mS (by decide +kernel)
theorem dumpBytes_wrong3 : ¬L2 DumpBytesAt (fun v W => three W "<value><base64>\n" "</base64></value>\n" (do asciiOf (← call "base64.b64encode" [v]))) := no2 dumpBytes_iff (bytesV (cs "a")) outW ["out"] (tell [ok (bytesV (cs "YQ=="))]) mS (by decide +kernel)
/-- `except UnicodeError` does not take the error of decode; so in the four below. -/
theorem dumpBytes_wrong4 : ¬L2 DumpBytesAt (fun v W => rebased "UnicodeError" (dumpBytes v W)) := no2 dumpBytes_iff (bytesV (cs "a")) outW [] (tell [ok (bytesV [200])]) mS (by decide +kernel)
theorem dumpDatetime_wrong1 : ¬L2 DumpDatetimeAt (fun v W => three W "<value><dateTime.iso8601>" "</dateTime.iso8601></value>\n" (do return .str (← strM v))) := no2 dumpDatetime_iff six outW ["out"] (tell [ok (st "a")]) mS (by decide +kernel)
theorem dumpDatetime_wrong2 : ¬L2 DumpDatetimeAt (fun v W => three W "<value><dateTime>" "</dateTime></value>\n" (strftime v)) := no2 dumpDatetime_iff six outW ["out"] (tell []) mS (by decide +kernel)
/-- The text is made before the first piece is written. -/
theorem dumpDatetime_wrong3 : ¬L2 DumpDatetimeAt (fun v W => do let t ← strftime v; three W "<value><dateTime.iso8601>" "</dateTime.iso8601></value>\n" (return t)) := no2 dumpDatetime_iff (Dt.tupleV []) outW ["out"] (tell []) mS (by decide +kernel)

def abc : V := V.list [.int 5, st "<"]
def arrayBy (what : String) (z : String) (keep : Bool) (n : Nat) (v W : V) : M V := do
  let i ← number (← call "id" [v])
  let _ ← enter what i
  let _ ← putM W (st "<value><array><data>\n")
  let _ ← forV v (fun x => dumpM n x W) n
  let _ ← putM W (st z)
  if keep = true then return .none else leave i
theorem dumpArray_wrong1 : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (arrayBy "cannot marshal recursive dictionaries" "</data></array></value>\n" false) := noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 abc outW ["out"] (tell [ok (.int 7)]) (mS [("self.memo", dictV [(.int 7, .none)])]) (by decide +kernel)
/-- The id stays in the memo, so that a second use of the list is an error. -/
theorem dumpArray_wrong2 : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (arrayBy "cannot marshal recursive sequences" "</data></array></value>\n" true) := noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 abc outW ["self.memo"] (tell [ok (.int 7)]) mS (by decide +kernel)
theorem dumpArray_wrong3 : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (arrayBy "cannot marshal recursive sequences" "</data></array></value>" false) := noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 abc outW ["out"] (tell [ok (.int 7)]) mS (by decide +kernel)
/-- No memo -/
theorem dumpArray_wrong4 : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (fun n v W => do
    let _ ← call "id" [v]; let _ ← putM W (st "<value><array><data>\n"); let _ ← forV v (fun x => dumpM n x W) n; let _ ← putM W (st "</data></array></value>\n"); return .none) :=
  noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 abc outW ["out"] (tell [ok (.int 7)]) (mS [("self.memo", dictV [(.int 7, .none)])]) (by decide +kernel)
theorem dumpArray_wrong5 : ¬Ln (fun n => DumpArrayAt (DumpAt n) n) (fun n v W => rebased "UnicodeError" (arrayA n v W)) := noN (m := arrayA) (dumpArray_iff fun _ _ _ => dump_iff) 3 (V.list [bytesV (cs "a")]) outW [] (tell [ok (.int 7), ok (bytesV [200])]) mS (by decide +kernel)
theorem struct_wrong {p : Option V → Nat → V → V → M V} (f n v W ns w s) (d : look ns (p f n v W w s) ≠ look ns (structA f n v W w s)) : ¬StructLaw p := fun L => noN (m := structA f) (dumpStruct_iff fun _ _ _ => dump_iff) n v W ns w s d (L f)
def memberBy (n : Nat) (W : V) (name : V → M V) (p : V) : M V := do
  let (k, v) ← duoM p
  let _ ← putM W (st "<member>\n")
  isA (isStr k) k (cls "str") (do let _ ← nameTag W (← name k); let _ ← dumpM n v W; putM W (st "</member>\n")) (raise noKey)
def structBy (body : Nat → V → V → M V) (keep : Bool) (n : Nat) (v W : V) : M V := do
  let i ← number (← call "id" [v])
  let _ ← enter "cannot marshal recursive dictionaries" i
  let _ ← putM W (st "<value><struct>\n")
  let _ ← forV (← itemsM v) (body n W) n
  let _ ← putM W (st "</struct></value>\n")
  if keep = true then return .none else leave i
def lt1 : V := dictV [(st "<", .int 1)]
/-- The names are not escaped. -/
theorem dumpStruct_wrong1 : ¬StructLaw (fun _ => structBy (fun n W => memberBy n W fun k => return k) false) := struct_wrong none 3 lt1 outW ["out"] (tell [ok (.int 7)]) mS (by decide +kernel)
/-- A key that is no text is written as one. -/
theorem dumpStruct_wrong2 : ¬StructLaw (fun f => structBy (fun n W p => do let (k, v) ← duoM p; member (dumpM n) W f (Dt.tupleV [.str (← strM k), v])) false) := struct_wrong none 3 (dictV [(.int 1, .int 1)]) outW ["out"] (tell [ok (.int 7)]) mS (by decide +kernel)
/-- The key is looked at before <member> is written. -/
theorem dumpStruct_wrong3 : ¬StructLaw (fun f => structBy (fun n W p => do let (k, _) ← duoM p; if isStr k = true then member (dumpM n) W f p else raise noKey) false) := struct_wrong none 3 (dictV [(.int 1, .int 1)]) outW ["out"] (tell [ok (.int 7)]) mS (by decide +kernel)
theorem dumpStruct_wrong4 : ¬StructLaw (fun f => structBy (fun n W => member (dumpM n) W f) true) := struct_wrong none 3 lt1 outW ["self.memo"] (tell [ok (.int 7)]) mS (by decide +kernel)
theorem dumpStruct_wrong5 : ¬StructLaw (fun _ => structA none) := struct_wrong (some (.obj 1)) 3 lt1 outW ["out"] (tell [ok (.int 7), ok (st "x")]) mS (by decide +kernel)
theorem dumpStruct_wrong6 : ¬StructLaw (fun f n v W => rebased "UnicodeError" (structA f n v W)) := struct_wrong none 3 (dictV [(st "a", bytesV (cs "a"))]) outW [] (tell [ok (.int 7), ok (bytesV [200])]) mS (by decide +kernel)
/-- `%` takes only a tuple itself apart: what escape answers is an object of a subclass of tuple. -/
theorem dumpStruct_wrong7 : ¬StructLaw (fun f n v W => unseen "members of " (structA f n v W)) := struct_wrong (some (.obj 1)) 3 lt1 outW ["out"] (tell [ok (.int 7), ok (.obj 9), ok (st "(...)")]) (mS [("members of 9", V.list [st "x"])]) (by decide +kernel)
/-- A DateTime or Binary is written by its attributes. -/
theorem dumpInstance_wrong1 : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => do let _ ← classOf v; structA none n (← method ".__dict__" v []) W) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW ["out"] (tell [ok (cls "Binary"), ok lt1, ok (.int 7)]) mS (by decide +kernel)
/-- self.write stays. -/
theorem dumpInstance_wrong2 : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => do
    let c ← classOf v; if c = cls "DateTime" ∨ c = cls "Binary" then do set "self.write" W; let _ ← call "encode" [v, me]; return .none else do structA none n (← method ".__dict__" v []) W) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW ["self.write"] (tell [ok (cls "Binary")]) mS (by decide +kernel)
/-- Binary is no wrapper. -/
theorem dumpInstance_wrong3 : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => do
    let c ← classOf v; if c = cls "DateTime" then do set "self.write" W; let _ ← call "encode" [v, me]; let _ ← delA "self.write" "Marshaller"; return .none else do structA none n (← method ".__dict__" v []) W) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW ["out"] (tell [ok (cls "Binary"), ok lt1, ok (.int 7)]) mS (by decide +kernel)
theorem dumpInstance_wrong4 : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => rebased "UnicodeError" (instanceA n v W)) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW [] (tell [ok (cls "C"), ok (dictV [(st "a", bytesV (cs "a"))]), ok (.int 7), ok (bytesV [200])]) mS (by decide +kernel)
/-- The dump_struct of a subclass is not asked. -/
theorem dumpInstance_wrong5 : ¬Ln (fun n => DumpInstanceAt (DumpAt n) n) (fun n v W => unseen "own " (instanceA n v W)) :=
  noN (m := instanceA) (dumpInstance_iff fun _ _ _ => dump_iff) 3 (.obj 1) outW ["out"] (tell [ok (cls "C"), ok lt1, ok (.int 7)]) (mS [("own self.dump_struct", .bool true)]) (by decide +kernel)
/-- An unknown type is written by its text. -/
theorem dump_wrong1 : ¬Ln DumpAt (fun n v W => if known v = true then dumpM n v W else do let _ ← call "type" [v]; dumpUnicode (.str (← strM v)) W none) := noN dump_iff 3 (.obj 1) outW ["out"] (tell [ok (.obj 2), no, ok (.obj 2), ok (st "C")]) mS (by decide +kernel)
def dumpBy (mro has : Bool) : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | n + 1, v, W => do
    match wayOf (← typeM v) with
    | some m => go (dumpM n) n v W m
    | none =>
      if has = true then do ifM (← call "hasattr" [v, st "__dict__"]) (do
        if mro = true then (do let _ ← overMro v n; dumpInstance (dumpM n) n v W) else dumpInstance (dumpM n) n v W) (cannot v)
      else do let _ ← overMro v n; dumpInstance (dumpM n) n v W
/-- A subclass of str or int is written as an instance. -/
theorem dump_wrong2 : ¬Ln DumpAt (dumpBy false true) := noN dump_iff 3 (.obj 1) outW ["out"] (tell [ok (.obj 2), yes, ok (.obj 2), ok (V.list [.obj 2, cls "str"]), ok (.obj 2), ok (st "C")]) mS (by decide +kernel)
/-- `hasattr(value, '__dict__')` is not asked. -/
theorem dump_wrong3 : ¬Ln DumpAt (dumpBy true false) := noN dump_iff 3 (.obj 1) outW ["out"] (tell [ok (.obj 2), no, ok (.obj 2), ok (st "C")]) mS (by decide +kernel)
/-- True is written as an int, since bool is a subclass of int. -/
theorem dump_wrong4 : ¬Ln DumpAt (fun n v W => match n, v with | n + 1, .bool b => go (dumpM n) n (.bool b) W .long | n, v => dumpM n v W) := noN dump_iff 3 (.bool true) outW ["out"] (tell []) mS (by decide +kernel)
theorem dump_wrong5 : ¬Ln DumpAt (fun n v W => rebased "UnicodeError" (dumpM n v W)) := noN dump_iff 3 (bytesV (cs "a")) outW [] (tell [ok (bytesV [200])]) mS (by decide +kernel)
theorem dumps_wrong {p : Nat → V → M V} (n v w s) (d : look [] (p n v w s) ≠ look [] (dumps n v w s)) : ¬DumpsLaw p := fun L => no1 (At := DumpsAt n) (m := dumps n) dumps_iff v [] w s d (L.1 n)
/-- Without values there is no <params> at all. -/
theorem dumps_wrong1 : ¬DumpsLaw (fun n v => if v = Dt.tupleV [] then return st "" else dumps n v) := dumps_wrong 3 (Dt.tupleV []) (tell []) mS (by decide +kernel)
/-- A Fault is a parameter as others. -/
theorem dumps_wrong2 : ¬DumpsLaw (fun n v => if known v = true then dumps n v else do let _ ← call "isinstance" [v, cls "Fault"]; dumps n (Dt.tupleV [v])) := dumps_wrong 4 (.obj 1) (tell [yes, ok (.int 1), ok (st "m"), ok (.int 7)]) mS (by decide +kernel)
/-- The value itself is the one parameter. -/
theorem dumps_wrong3 : ¬DumpsLaw (fun n v => dumps n (Dt.tupleV [v])) := dumps_wrong 4 (Dt.tupleV [.int 1]) (tell []) mS (by decide +kernel)
/-- What an earlier call has written comes first. -/
theorem dumps_wrong4 : ¬DumpsLaw (fun n v => do let _ ← writeAll n v; joinM (← outList)) := dumps_wrong 4 (Dt.tupleV [.int 1]) (tell []) (mS [("out", V.list [st "x"])]) (by decide +kernel)
theorem dumps_wrong5 : ¬DumpsLaw (fun n v => rebased "UnicodeError" (dumps n v)) := dumps_wrong 4 (Dt.tupleV [bytesV (cs "a")]) (tell [ok (bytesV [200])]) mS (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
