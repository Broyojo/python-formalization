import PyLean.TextLibs.Lzb.Zstd

/-! Lib/encodings/utf_8_sig.py, utf_16.py and utf_32.py, CPython 3.15.2: the mirrors with their laws. The line numbers without a file are those of utf_8_sig.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `codecs.BOM_UTF8` -/
def bomT : T := [239, 187, 191]
/-! ### What the classes of the three files share: c is the class of codecs that is called, n the attribute that says what was seen, and v its first value. -/
/-- __init__(self, errors='strict') -/
def bomInit (c n : String) (v : V) (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let _ ← fn (c++".__init__") [a.1, e] []; let _ ← sets a.1 n v; return V.none
def BomInit (c n : String) (v : V) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → On (w.ask (c++".__init__") [a.1, e] s []) y fun _ s => Put a.1 n v w s y fun s => y = (.ok (V.none), s)
theorem bomInit_iff {c n v a w s y} : BomInit c n v a w s y ↔ Gives (bomInit c n v a) w s y := by
  unfold BomInit bomInit; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- StreamWriter.__init__(self, stream, errors='strict'): utf_16.py:105-107 -/
def bomWriter (n : String) (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "strict"); let _ ← fn "codecs.StreamWriter.__init__" [a.1, a.2.1, e] []; let _ ← sets a.1 n .none; return V.none
def BomWriter (n : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "strict") e → On (w.ask "codecs.StreamWriter.__init__" [a.1, a.2.1, e] s []) y fun _ s => Put a.1 n .none w s y fun s => y = (.ok (V.none), s)
theorem bomWriter_iff {n a w s y} : BomWriter n a w s y ↔ Gives (bomWriter n a) w s y := by
  unfold BomWriter bomWriter; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- The same with the attribute set first: utf_32.py:100-102 -/
def bomEarly (n : String) (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "strict"); let _ ← sets a.1 n .none; let _ ← fn "codecs.StreamWriter.__init__" [a.1, a.2.1, e] []; return V.none
def BomEarly (n : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "strict") e → Put a.1 n .none w s y fun s => On (w.ask "codecs.StreamWriter.__init__" [a.1, a.2.1, e] s []) y fun _ s => y = (.ok (V.none), s)
theorem bomEarly_iff {n a w s y} : BomEarly n a w s y ↔ Gives (bomEarly n a) w s y := by
  unfold BomEarly bomEarly; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- reset(self) where the attribute is set -/
def bomReset (c n : String) (v : V) (o : V) : L V := do let _ ← fn (c++".reset") [o] []; let _ ← sets o n v; return V.none
def BomReset (c n : String) (v : V) (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask (c++".reset") [o] s []) y fun _ s => Put o n v w s y fun s => y = (.ok (V.none), s)
theorem bomReset_iff {c n v o w s y} : BomReset c n v o w s y ↔ Gives (bomReset c n v o) w s y := by
  unfold BomReset bomReset; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- reset(self) where the method that was put into self is taken away -/
def bomClear (c n : String) (o : V) : L V := do let _ ← fn (c++".reset") [o] []; match ← tryL (α := V) (fn "delattr" [o, st n] [] >>= fun x => return x) ["AttributeError"] with | .inl _e => (return V.none) | .inr _x => (return V.none)
def BomClear (c n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask (c++".reset") [o] s []) y fun _ s => Caught (fun z' : R V => On (w.ask "delattr" [o, st n] s []) z' fun x s => z' = (.ok (x), s)) ["AttributeError"] y (fun _e s => y = (.ok (V.none), s)) (fun _x s => y = (.ok (V.none), s))
theorem bomClear_iff {c n o w s y} : BomClear c n o w s y ↔ Gives (bomClear c n o) w s y := by
  unfold BomClear bomClear; exact step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- getregentry(): utf_8_sig.py:121-130, utf_16.py:146-155, utf_32.py:141-150; n is the name of the codec. -/
def bomEntry (n : String) (_u : Unit) : L V := fn "codecs.CodecInfo" [] [(cs "name", st n), (cs "encode", cls "encode"), (cs "decode", cls "decode"), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder"), (cs "streamreader", cls "StreamReader"), (cs "streamwriter", cls "StreamWriter")] >>= fun r => return r
def BomEntry (n : String) (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.CodecInfo" [] s [(cs "name", st n), (cs "encode", cls "encode"), (cs "decode", cls "decode"), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder"), (cs "streamreader", cls "StreamReader"), (cs "streamwriter", cls "StreamWriter")]) y fun r s => y = (.ok (r), s)
theorem bomEntry_iff {n _u w s y} : BomEntry n _u w s y ↔ Gives (bomEntry n _u) w s y := by
  unfold BomEntry bomEntry; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

/-! ### utf_8_sig.py -/
def bomB : V := bytesV bomT
/-- `v[:3] == codecs.BOM_UTF8` -/
def bomHead (v : V) : L Bool := do let h ← lift (Wh.cutM v "slice(None, 3, None)" (fun _ l => l.take 3)); let b ← lift (eqZ h bomB); lift (truthM b) >>= fun b => return b
def BomHead (v : V) (w : World) (s : S) (y : R Bool) : Prop := Wh.Cut v "slice(None, 3, None)" (fun _ l => l.take 3) w s y fun h s => EqZ w y h bomB s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem bomHead_iff {v w s y} : BomHead v w s y ↔ Gives (bomHead v) w s y := by
  unfold BomHead bomHead; exact step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- A bytes object starts with one of l, where a member that is not bytes-like is a TypeError. -/
def bomAny : List V → L Bool
  | [] => return false
  | x :: l => if isObj x = true then fail badShape else optL (rawIn x) (fun t => if t.isPrefixOf bomT = true then return true else bomAny l) (fail (typeX (cs "a bytes-like object is required, not '" ++ (kindName x ++ cs "'"))))
def BomAny : List V → S → R Bool → Prop
  | [], s, y => y = (.ok false, s)
  | x :: l, s, y => (isObj x = true → y = (.error badShape, s)) ∧ (¬isObj x = true → (∀ t, rawIn x = some t → (t.isPrefixOf bomT = true → y = (.ok true, s)) ∧ (¬t.isPrefixOf bomT = true → BomAny l s y)) ∧ (rawIn x = none → y = (.error (typeX (cs "a bytes-like object is required, not '" ++ (kindName x ++ cs "'"))), s)))
theorem bomAny_iff {w s y} : ∀ {l}, BomAny l s y ↔ Gives (bomAny l) w s y
  | [] => gives_pure
  | _ :: _ => gives_if gives_raise (optL_iff (fun _ => gives_if gives_pure bomAny_iff) gives_raise)
def bomEach (l : List V) : L Bool := bomAny l
def BomEach (l : List V) (_ : World) (s : S) (y : R Bool) : Prop := BomAny l s y
theorem bomEach_iff {l w s y} : BomEach l w s y ↔ Gives (bomEach l) w s y := bomAny_iff
/-- `codecs.BOM_UTF8.startswith(v)` for a v that has a length -/
def bomStarts (v : V) : L Bool := optL (rawIn v) (fun t => (return t.isPrefixOf bomT)) (do if isObj v = true then askF "codecs.BOM_UTF8.startswith" [v] [] >>= fun b => return b else do if isTuple v = true then bomEach ((itemsU v).getD []) else fail (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not " ++ kindName v)))
def BomStarts (v : V) (w : World) (s : S) (y : R Bool) : Prop := (∀ t, (rawIn v) = some t → y = (.ok (t.isPrefixOf bomT), s)) ∧ ((rawIn v) = none → (isObj v = true → Behind (AskF "codecs.BOM_UTF8.startswith" [v] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → (isTuple v = true → BomEach ((itemsU v).getD []) w s y) ∧ (¬(isTuple v = true) → y = (.error (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not " ++ kindName v)), s))))
theorem bomStarts_iff {v w s y} : BomStarts v w s y ↔ Gives (bomStarts v) w s y := by
  unfold BomStarts bomStarts; exact optL_iff (fun _ => gives_pure) (gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_if (bomEach_iff) (gives_raise)))
/-- `codecs.BOM_UTF8 + codecs.utf_8_encode(i, e)[0]` -/
def bomJoin (i e : V) : L V := do let r ← fn "codecs.utf_8_encode" [i, e] []; let x ← lift (itemAt r 0); lift (plusM "+" bomB x) >>= fun r => return r
def BomJoin (i e : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.utf_8_encode" [i, e] s []) y fun r s => ItemAt r 0 w s y fun x s => PlusAt "+" bomB x w s y fun r s => y = (.ok (r), s)
theorem bomJoin_iff {i e w s y} : BomJoin i e w s y ↔ Gives (bomJoin i e) w s y := by
  unfold BomJoin bomJoin; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure
/-- encode(input, errors='strict') (:14-16) -/
def bomEncode (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let p ← bomJoin a.1 e; let n ← lift (lenZ a.1); return V.list [p, .int n]
def BomEncode (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → Behind (BomJoin a.1 e w s) y fun p s => LenZ a.1 w s y fun n s => y = (.ok (V.list [p, .int n]), s)
theorem bomEncode_iff {a w s y} : BomEncode a w s y ↔ Gives (bomEncode a) w s y := by
  unfold BomEncode bomEncode; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => bomJoin_iff) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure)
/-- `(output, consumed) = r`, and `(output, consumed+k)` -/
def bomMore (r : V) (k : Int) : L V := do let u ← lift (unpackS 2 r); let n ← lift (plusM "+" (nthV u 1) (.int k)); return V.list [nthV u 0, n]
def BomMore (r : V) (k : Int) (w : World) (s : S) (y : R V) : Prop := UnpackS 2 r w s y fun u s => PlusAt "+" (nthV u 1) (.int k) w s y fun n s => y = (.ok (V.list [nthV u 0, n]), s)
theorem bomMore_iff {r k w s y} : BomMore r k w s y ↔ Gives (bomMore r k) w s y := by
  unfold BomMore bomMore; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure
/-- decode(input, errors='strict') (:18-24) -/
def bomDecode (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let h ← bomHead a.1; if h = true then do let i ← lift (Wh.cutM a.1 "slice(3, None, None)" (fun _ l => l.drop 3)); let r ← fn "codecs.utf_8_decode" [i, e, .bool true] []; bomMore r 3 else do let r ← fn "codecs.utf_8_decode" [a.1, e, .bool true] []; bomMore r 0
def BomDecode (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → Behind (BomHead a.1 w s) y fun h s => (h = true → Wh.Cut a.1 "slice(3, None, None)" (fun _ l => l.drop 3) w s y fun i s => On (w.ask "codecs.utf_8_decode" [i, e, .bool true] s []) y fun r s => BomMore r 3 w s y) ∧ (¬h = true → On (w.ask "codecs.utf_8_decode" [a.1, e, .bool true] s []) y fun r s => BomMore r 0 w s y)
theorem bomDecode_iff {a w s y} : BomDecode a w s y ↔ Gives (bomDecode a) w s y := by
  unfold BomDecode bomDecode; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => bomHead_iff) fun _ _ => gives_if (step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => bomMore_iff) (step_iff (fun _ h => on_iff h) fun _ _ => bomMore_iff))
/-- encode(self, input, final=False) of an IncrementalEncoder -/
structure BomIncBy where
  self : V
  input : V
  final : Option V
/-- IncrementalEncoder.encode() (:31-37) -/
def bomIncEnc (a : BomIncBy) : L V := do let f ← flagL a.self "first"; if f = true then do let _ ← sets a.self "first" (.int 0); let e ← rd a.self "errors"; bomJoin a.input e else do let e ← rd a.self "errors"; let r ← fn "codecs.utf_8_encode" [a.input, e] []; lift (itemAt r 0) >>= fun x => return x
def BomIncEnc (a : BomIncBy) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "first" w s) y fun f s => (f = true → Put a.self "first" (.int 0) w s y fun s => ReadP a.self "errors" w s y fun e s => BomJoin a.input e w s y) ∧ (¬f = true → ReadP a.self "errors" w s y fun e s => On (w.ask "codecs.utf_8_encode" [a.input, e] s []) y fun r s => ItemAt r 0 w s y fun x s => y = (.ok (x), s))
theorem bomIncEnc_iff {a w s y} : BomIncEnc a w s y ↔ Gives (bomIncEnc a) w s y := by
  unfold BomIncEnc bomIncEnc; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => bomJoin_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)
/-- IncrementalEncoder.getstate() (:43-44) -/
def bomState (o : V) : L V := rd o "first" >>= fun f => return f
def BomState (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "first" w s y fun f s => y = (.ok (f), s)
theorem bomState_iff {o w s y} : BomState o w s y ↔ Gives (bomState o) w s y := by
  unfold BomState bomState; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- IncrementalEncoder.setstate(state) (:46-47) -/
def bomPut (a : V × V) : L V := do let _ ← sets a.1 "first" a.2; return V.none
def BomPut (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "first" a.2 w s y fun s => y = (.ok (V.none), s)
theorem bomPut_iff {a w s y} : BomPut a w s y ↔ Gives (bomPut a) w s y := by
  unfold BomPut bomPut; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _buffer_decode(self, input, errors, final) -/
structure BomBufBy where
  self : V
  input : V
  errors : V
  final : V
/-- (:69) -/
def bomPlain (a : BomBufBy) : L V := fn "codecs.utf_8_decode" [a.input, a.errors, a.final] [] >>= fun r => return r
def BomPlain (a : BomBufBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.utf_8_decode" [a.input, a.errors, a.final] s []) y fun r s => y = (.ok (r), s)
theorem bomPlain_iff {a w s y} : BomPlain a w s y ↔ Gives (bomPlain a) w s y := by
  unfold BomPlain bomPlain; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- IncrementalDecoder._buffer_decode() (:54-69) -/
def bomBuffer (a : BomBufBy) : L V := do let f ← flagL a.self "first"; if f = true then do let n ← lift (lenZ a.input); if n < 3 then do let b ← bomStarts a.input; if b = true then return V.list [st "", .int 0] else do let _ ← sets a.self "first" (.int 0); bomPlain a else do let _ ← sets a.self "first" (.int 0); let h ← bomHead a.input; if h = true then do let i ← lift (Wh.cutM a.input "slice(3, None, None)" (fun _ l => l.drop 3)); let r ← fn "codecs.utf_8_decode" [i, a.errors, a.final] []; bomMore r 3 else bomPlain a else bomPlain a
def BomBuffer (a : BomBufBy) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "first" w s) y fun f s => (f = true → LenZ a.input w s y fun n s => (n < 3 → Behind (BomStarts a.input w s) y fun b s => (b = true → y = (.ok (V.list [st "", .int 0]), s)) ∧ (¬b = true → Put a.self "first" (.int 0) w s y fun s => BomPlain a w s y)) ∧ (¬(n < 3) → Put a.self "first" (.int 0) w s y fun s => Behind (BomHead a.input w s) y fun h s => (h = true → Wh.Cut a.input "slice(3, None, None)" (fun _ l => l.drop 3) w s y fun i s => On (w.ask "codecs.utf_8_decode" [i, a.errors, a.final] s []) y fun r s => BomMore r 3 w s y) ∧ (¬h = true → BomPlain a w s y))) ∧ (¬f = true → BomPlain a w s y)
theorem bomBuffer_iff {a w s y} : BomBuffer a w s y ↔ Gives (bomBuffer a) w s y := by
  unfold BomBuffer bomBuffer; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => bomStarts_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => bomPlain_iff)) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => bomHead_iff) fun _ _ => gives_if (step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => bomMore_iff) (bomPlain_iff))) (bomPlain_iff)
/-- IncrementalDecoder.getstate() (:75-78) -/
def bomDecState (o : V) : L V := do let r ← fn "codecs.BufferedIncrementalDecoder.getstate" [o] []; let x ← lift (itemAt r 0); let f ← rd o "first"; return V.list [x, f]
def BomDecState (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.BufferedIncrementalDecoder.getstate" [o] s []) y fun r s => ItemAt r 0 w s y fun x s => ReadP o "first" w s y fun f s => y = (.ok (V.list [x, f]), s)
theorem bomDecState_iff {o w s y} : BomDecState o w s y ↔ Gives (bomDecState o) w s y := by
  unfold BomDecState bomDecState; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- IncrementalDecoder.setstate(state) (:80-83) -/
def bomDecPut (a : V × V) : L V := do let _ ← fn "codecs.BufferedIncrementalDecoder.setstate" [a.1, a.2] []; let x ← lift (itemAt a.2 1); let _ ← sets a.1 "first" x; return V.none
def BomDecPut (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.BufferedIncrementalDecoder.setstate" [a.1, a.2] s []) y fun _ s => ItemAt a.2 1 w s y fun x s => Put a.1 "first" x w s y fun s => y = (.ok (V.none), s)
theorem bomDecPut_iff {a w s y} : BomDecPut a w s y ↔ Gives (bomDecPut a) w s y := by
  unfold BomDecPut bomDecPut; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- encode(self, input, errors='strict') of a StreamWriter, and decode() of a StreamReader -/
structure BomStreamBy where
  self : V
  input : V
  errors : Option V
/-- StreamWriter.encode() (:93-95) -/
def bomWrite (a : BomStreamBy) : L V := do let e := dflt a.errors (st "strict"); let _ ← sets a.self "encode" (cls "codecs.utf_8_encode"); bomEncode (a.input, some e)
def BomWrite (a : BomStreamBy) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.errors (st "strict") e → Put a.self "encode" (cls "codecs.utf_8_encode") w s y fun s => BomEncode (a.input, some e) w s y
theorem bomWrite_iff {a w s y} : BomWrite a w s y ↔ Gives (bomWrite a) w s y := by
  unfold BomWrite bomWrite; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => bomEncode_iff)
/-- (:115-117) -/
def bomReadOn (a : BomStreamBy) (e : V) : L V := do let _ ← sets a.self "decode" (cls "codecs.utf_8_decode"); fn "codecs.utf_8_decode" [a.input, e] [] >>= fun r => return r
def BomReadOn (a : BomStreamBy) (e : V) (w : World) (s : S) (y : R V) : Prop := Put a.self "decode" (cls "codecs.utf_8_decode") w s y fun s => On (w.ask "codecs.utf_8_decode" [a.input, e] s []) y fun r s => y = (.ok (r), s)
theorem bomReadOn_iff {a e w s y} : BomReadOn a e w s y ↔ Gives (bomReadOn a e) w s y := by
  unfold BomReadOn bomReadOn; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- StreamReader.decode() (:105-117) -/
def bomRead (a : BomStreamBy) : L V := do let e := dflt a.errors (st "strict"); let n ← lift (lenZ a.input); if n < 3 then do let b ← bomStarts a.input; if b = true then return V.list [st "", .int 0] else bomReadOn a e else do let h ← bomHead a.input; if h = true then do let _ ← sets a.self "decode" (cls "codecs.utf_8_decode"); let i ← lift (Wh.cutM a.input "slice(3, None, None)" (fun _ l => l.drop 3)); let r ← fn "codecs.utf_8_decode" [i, e] []; bomMore r 3 else bomReadOn a e
def BomRead (a : BomStreamBy) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.errors (st "strict") e → LenZ a.input w s y fun n s => (n < 3 → Behind (BomStarts a.input w s) y fun b s => (b = true → y = (.ok (V.list [st "", .int 0]), s)) ∧ (¬b = true → BomReadOn a e w s y)) ∧ (¬(n < 3) → Behind (BomHead a.input w s) y fun h s => (h = true → Put a.self "decode" (cls "codecs.utf_8_decode") w s y fun s => Wh.Cut a.input "slice(3, None, None)" (fun _ l => l.drop 3) w s y fun i s => On (w.ask "codecs.utf_8_decode" [i, e] s []) y fun r s => BomMore r 3 w s y) ∧ (¬h = true → BomReadOn a e w s y))
theorem bomRead_iff {a w s y} : BomRead a w s y ↔ Gives (bomRead a) w s y := by
  unfold BomRead bomRead; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => bomStarts_iff) fun _ _ => gives_if (gives_pure) (bomReadOn_iff)) (behind_iff (fun _ => bomHead_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => bomMore_iff) (bomReadOn_iff)))

/-! ### utf_16.py and utf_32.py -/
/-- What differs between the two: the begin of the names of the functions of codecs, the name of the codec, and the bytes of its mark -/
structure BomKind where
  fns : String
  name : String
  size : Int
def bom16 : BomKind := ⟨"codecs.utf_16", "utf-16", 2⟩
def bom32 : BomKind := ⟨"codecs.utf_32", "utf-32", 4⟩
/-- decode(input, errors='strict'): utf_16.py:15-16, utf_32.py:10-11 -/
def bomWide (k : BomKind) (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); fn (k.fns++"_decode") [a.1, e, .bool true] [] >>= fun r => return r
def BomWide (k : BomKind) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → On (w.ask (k.fns++"_decode") [a.1, e, .bool true] s []) y fun r s => y = (.ok (r), s)
theorem bomWide_iff {k a w s y} : BomWide k a w s y ↔ Gives (bomWide k a) w s y := by
  unfold BomWide bomWide; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `sys.byteorder == t` -/
def bomOrder (t : String) : L Bool := do let x ← rd (cls "sys") "byteorder"; let b ← lift (eqZ x (st t)); lift (truthM b) >>= fun b => return b
def BomOrder (t : String) (w : World) (s : S) (y : R Bool) : Prop := ReadP (cls "sys") "byteorder" w s y fun x s => EqZ w y x (st t) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem bomOrder_iff {t w s y} : BomOrder t w s y ↔ Gives (bomOrder t) w s y := by
  unfold BomOrder bomOrder; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- self.encoder for the order of this machine: utf_16.py:26-29, 48-51, 117-120, utf_32.py:21-24, 43-46, 112-115 -/
def bomNative (k : BomKind) (o : V) : L V := do let b ← bomOrder "little"; if b = true then do let _ ← sets o "encoder" (cls (k.fns++"_le_encode")); return V.none else do let _ ← sets o "encoder" (cls (k.fns++"_be_encode")); return V.none
def BomNative (k : BomKind) (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (BomOrder "little" w s) y fun b s => (b = true → Put o "encoder" (cls (k.fns++"_le_encode")) w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → Put o "encoder" (cls (k.fns++"_be_encode")) w s y fun s => y = (.ok (V.none), s))
theorem bomNative_iff {k o w s y} : BomNative k o w s y ↔ Gives (bomNative k o) w s y := by
  unfold BomNative bomNative; exact behind_iff (fun _ => bomOrder_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- IncrementalEncoder.encode(): utf_16.py:23-31, utf_32.py:18-26 -/
def bomWideInc (k : BomKind) (a : BomIncBy) : L V := do let f ← rd a.self "encoder"; if f = .none then do let e ← rd a.self "errors"; let r ← fn (k.fns++"_encode") [a.input, e] []; let x ← lift (itemAt r 0); let _ ← bomNative k a.self; return x else do let f ← rd a.self "encoder"; let e ← rd a.self "errors"; let r ← app f [a.input, e] []; lift (itemAt r 0) >>= fun x => return x
def BomWideInc (k : BomKind) (a : BomIncBy) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "encoder" w s y fun f s => (f = .none → ReadP a.self "errors" w s y fun e s => On (w.ask (k.fns++"_encode") [a.input, e] s []) y fun r s => ItemAt r 0 w s y fun x s => Behind (BomNative k a.self w s) y fun _ s => y = (.ok (x), s)) ∧ (¬f = .none → ReadP a.self "encoder" w s y fun f s => ReadP a.self "errors" w s y fun e s => Called f [a.input, e] [] w s y fun r s => ItemAt r 0 w s y fun x s => y = (.ok (x), s))
theorem bomWideInc_iff {k a w s y} : BomWideInc k a w s y ↔ Gives (bomWideInc k a) w s y := by
  unfold BomWideInc bomWideInc; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => bomNative_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure)
/-- IncrementalEncoder.getstate(): utf_16.py:37-42, utf_32.py:32-37 -/
def bomWideState (o : V) : L V := do let f ← rd o "encoder"; return .int (if f = .none then 2 else 0)
def BomWideState (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "encoder" w s y fun f s => y = (.ok (.int (if f = .none then 2 else 0)), s)
theorem bomWideState_iff {o w s y} : BomWideState o w s y ↔ Gives (bomWideState o) w s y := by
  unfold BomWideState bomWideState; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- IncrementalEncoder.setstate(state): utf_16.py:44-51, utf_32.py:39-46 -/
def bomWidePut (k : BomKind) (a : V × V) : L V := do let b ← lift (truthM a.2); if b = true then do let _ ← sets a.1 "encoder" .none; return V.none else bomNative k a.1
def BomWidePut (k : BomKind) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.2 w s y fun b s => (b = true → Put a.1 "encoder" .none w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → BomNative k a.1 w s y)
theorem bomWidePut_iff {k a w s y} : BomWidePut k a w s y ↔ Gives (bomWidePut k a) w s y := by
  unfold BomWidePut bomWidePut; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (bomNative_iff)
/-- The text of that UnicodeDecodeError -/
def bomWhy (k : BomKind) : T := cs ("'" ++ k.name ++ "' codec can't decode bytes in position 0-") ++ (Bd.num (k.size - 1) ++ cs ": Stream does not start with BOM")
/-- What is to be known of an object that is an input: name is the tp_name of its type; buf is none when it has no buffer, some none when a buffer of its bytes can be taken, as of a memoryview, an mmap, an array or an instance of a subclass of bytes, and some (some e) when this raises e, as for a memoryview that is released. -/
structure BomView where
  name : V → T
  buf : V → Option (Option X)
/-- A UnicodeDecodeError with the text t -/
def bomDecodeX (t : T) : X := builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] t
/-- `raise UnicodeDecodeError(name, i, 0, size, "Stream does not start with BOM")`, which takes the buffer of an i that is not bytes (Objects/exceptions.c:3838-3852, Objects/abstract.c:443-455) -/
def bomFail (k : BomKind) (i : V) (t : BomView) : L V := do if isObj i = true then optL (t.buf i) (fun b => (optL b (fun e => (fail e)) (fail (bomDecodeX (bomWhy k))))) (fail (typeX (cs "a bytes-like object is required, not '" ++ (cut100 (t.name i) ++ cs "'")))) else do if (rawIn i).isSome = true then fail (bomDecodeX (bomWhy k)) else fail (typeX (cs "a bytes-like object is required, not '" ++ (kindName i ++ cs "'")))
def BomFail (k : BomKind) (i : V) (t : BomView) (_ : World) (s : S) (y : R V) : Prop := (isObj i = true → (∀ b, (t.buf i) = some b → (∀ e, b = some e → y = (.error e, s)) ∧ (b = none → y = (.error (bomDecodeX (bomWhy k)), s))) ∧ ((t.buf i) = none → y = (.error (typeX (cs "a bytes-like object is required, not '" ++ (cut100 (t.name i) ++ cs "'"))), s))) ∧ (¬(isObj i = true) → ((rawIn i).isSome = true → y = (.error (bomDecodeX (bomWhy k)), s)) ∧ (¬((rawIn i).isSome = true) → y = (.error (typeX (cs "a bytes-like object is required, not '" ++ (kindName i ++ cs "'"))), s)))
theorem bomFail_iff {k i t w s y} : BomFail k i t w s y ↔ Gives (bomFail k i t) w s y := by
  unfold BomFail bomFail; exact gives_if (optL_iff (fun _ => optL_iff (fun _ => gives_raise) (gives_raise)) (gives_raise)) (gives_if (gives_raise) (gives_raise))
/-- The order that was found is kept in self.n: utf_16.py:61-69, 134-142, utf_32.py:56-64, 129-137 -/
def bomSeen (k : BomKind) (o : V) (n : String) (i r : V) (t : BomView) : L V := do let u ← lift (unpackS 3 r); let b ← lzEq (nthV u 2) (-1); if b = true then do let _ ← sets o n (cls (k.fns++"_le_decode")); return V.list [nthV u 0, nthV u 1] else do let b ← lzEq (nthV u 2) 1; if b = true then do let _ ← sets o n (cls (k.fns++"_be_decode")); return V.list [nthV u 0, nthV u 1] else do let b ← lift (geM (nthV u 1) (.int k.size)); let b ← lift (truthM b); if b = true then bomFail k i t else return V.list [nthV u 0, nthV u 1]
def BomSeen (k : BomKind) (o : V) (n : String) (i r : V) (t : BomView) (w : World) (s : S) (y : R V) : Prop := UnpackS 3 r w s y fun u s => Behind (LzEq (nthV u 2) (-1) w s) y fun b s => (b = true → Put o n (cls (k.fns++"_le_decode")) w s y fun s => y = (.ok (V.list [nthV u 0, nthV u 1]), s)) ∧ (¬b = true → Behind (LzEq (nthV u 2) 1 w s) y fun b s => (b = true → Put o n (cls (k.fns++"_be_decode")) w s y fun s => y = (.ok (V.list [nthV u 0, nthV u 1]), s)) ∧ (¬b = true → GeM (nthV u 1) (.int k.size) w s y fun b s => Truth b w s y fun b s => (b = true → BomFail k i t w s y) ∧ (¬b = true → y = (.ok (V.list [nthV u 0, nthV u 1]), s))))
theorem bomSeen_iff {k o n i r t w s y} : BomSeen k o n i r t w s y ↔ Gives (bomSeen k o n i r t) w s y := by
  unfold BomSeen bomSeen; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (bomFail_iff) (gives_pure)))
/-- IncrementalDecoder._buffer_decode(): utf_16.py:58-69, utf_32.py:53-64 -/
def bomWideBuf (k : BomKind) (a : BomBufBy × BomView) : L V := do let f ← rd a.1.self "decoder"; if f = .none then do let r ← fn (k.fns++"_ex_decode") [a.1.input, a.1.errors, .int 0, a.1.final] []; bomSeen k a.1.self "decoder" a.1.input r a.2 else do let f ← rd a.1.self "decoder"; let e ← rd a.1.self "errors"; app f [a.1.input, e, a.1.final] [] >>= fun r => return r
def BomWideBuf (k : BomKind) (a : BomBufBy × BomView) (w : World) (s : S) (y : R V) : Prop := ReadP a.1.self "decoder" w s y fun f s => (f = .none → On (w.ask (k.fns++"_ex_decode") [a.1.input, a.1.errors, .int 0, a.1.final] s []) y fun r s => BomSeen k a.1.self "decoder" a.1.input r a.2 w s y) ∧ (¬f = .none → ReadP a.1.self "decoder" w s y fun f s => ReadP a.1.self "errors" w s y fun e s => Called f [a.1.input, e, a.1.final] [] w s y fun r s => y = (.ok (r), s))
theorem bomWideBuf_iff {k a w s y} : BomWideBuf k a w s y ↔ Gives (bomWideBuf k a) w s y := by
  unfold BomWideBuf bomWideBuf; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => bomSeen_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- IncrementalDecoder.getstate(): utf_16.py:75-87, utf_32.py:70-82 -/
def bomWideDec (k : BomKind) (o : V) : L V := do let r ← fn "codecs.BufferedIncrementalDecoder.getstate" [o] []; let x ← lift (itemAt r 0); let f ← rd o "decoder"; if f = .none then return V.list [x, .int 2] else do let b ← bomOrder "big"; let f ← rd o "decoder"; return V.list [x, .int (if b = decide (f = cls (k.fns++"_be_decode")) then 0 else 1)]
def BomWideDec (k : BomKind) (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.BufferedIncrementalDecoder.getstate" [o] s []) y fun r s => ItemAt r 0 w s y fun x s => ReadP o "decoder" w s y fun f s => (f = .none → y = (.ok (V.list [x, .int 2]), s)) ∧ (¬f = .none → Behind (BomOrder "big" w s) y fun b s => ReadP o "decoder" w s y fun f s => y = (.ok (V.list [x, .int (if b = decide (f = cls (k.fns++"_be_decode")) then 0 else 1)]), s))
theorem bomWideDec_iff {k o w s y} : BomWideDec k o w s y ↔ Gives (bomWideDec k o) w s y := by
  unfold BomWideDec bomWideDec; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => bomOrder_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- IncrementalDecoder.setstate(state): utf_16.py:89-102, utf_32.py:84-97 -/
def bomWideSet (k : BomKind) (a : V × V) : L V := do let _ ← fn "codecs.BufferedIncrementalDecoder.setstate" [a.1, a.2] []; let x ← lift (itemAt a.2 1); let b ← lzEq x 0; if b = true then do let b ← bomOrder "big"; let _ ← sets a.1 "decoder" (cls (k.fns++(if b = true then "_be_decode" else "_le_decode"))); return V.none else do let b ← lzEq x 1; if b = true then do let b ← bomOrder "big"; let _ ← sets a.1 "decoder" (cls (k.fns++(if b = true then "_le_decode" else "_be_decode"))); return V.none else do let _ ← sets a.1 "decoder" .none; return V.none
def BomWideSet (k : BomKind) (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.BufferedIncrementalDecoder.setstate" [a.1, a.2] s []) y fun _ s => ItemAt a.2 1 w s y fun x s => Behind (LzEq x 0 w s) y fun b s => (b = true → Behind (BomOrder "big" w s) y fun b s => Put a.1 "decoder" (cls (k.fns++(if b = true then "_be_decode" else "_le_decode"))) w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → Behind (LzEq x 1 w s) y fun b s => (b = true → Behind (BomOrder "big" w s) y fun b s => Put a.1 "decoder" (cls (k.fns++(if b = true then "_le_decode" else "_be_decode"))) w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → Put a.1 "decoder" .none w s y fun s => y = (.ok (V.none), s)))
theorem bomWideSet_iff {k a w s y} : BomWideSet k a w s y ↔ Gives (bomWideSet k a) w s y := by
  unfold BomWideSet bomWideSet; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (behind_iff (fun _ => bomOrder_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => lzEq_iff) fun _ _ => gives_if (behind_iff (fun _ => bomOrder_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- StreamWriter.encode(): utf_16.py:113-122, utf_32.py:108-117 -/
def bomWideWrite (k : BomKind) (a : BomStreamBy) : L V := do let e := dflt a.errors (st "strict"); let f ← rd a.self "encoder"; if f = .none then do let r ← fn (k.fns++"_encode") [a.input, e] []; let _ ← bomNative k a.self; return r else do let f ← rd a.self "encoder"; app f [a.input, e] [] >>= fun r => return r
def BomWideWrite (k : BomKind) (a : BomStreamBy) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.errors (st "strict") e → ReadP a.self "encoder" w s y fun f s => (f = .none → On (w.ask (k.fns++"_encode") [a.input, e] s []) y fun r s => Behind (BomNative k a.self w s) y fun _ s => y = (.ok (r), s)) ∧ (¬f = .none → ReadP a.self "encoder" w s y fun f s => Called f [a.input, e] [] w s y fun r s => y = (.ok (r), s))
theorem bomWideWrite_iff {k a w s y} : BomWideWrite k a w s y ↔ Gives (bomWideWrite k a) w s y := by
  unfold BomWideWrite bomWideWrite; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => bomNative_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-- StreamReader.decode(): utf_16.py:133-142, utf_32.py:128-137 -/
def bomWideRead (k : BomKind) (a : BomStreamBy × BomView) : L V := do let e := dflt a.1.errors (st "strict"); let r ← fn (k.fns++"_ex_decode") [a.1.input, e, .int 0, .bool false] []; bomSeen k a.1.self "decode" a.1.input r a.2
def BomWideRead (k : BomKind) (a : BomStreamBy × BomView) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.1.errors (st "strict") e → On (w.ask (k.fns++"_ex_decode") [a.1.input, e, .int 0, .bool false] s []) y fun r s => BomSeen k a.1.self "decode" a.1.input r a.2 w s y
theorem bomWideRead_iff {k a w s y} : BomWideRead k a w s y ↔ Gives (bomWideRead k a) w s y := by
  unfold BomWideRead bomWideRead; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => bomSeen_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

