import PyLean.TextLibs.Bom.Model

/-! Lib/encodings/zlib_codec.py and bz2_codec.py, and getregentry() of punycode.py and idna.py, CPython 3.15.2: the mirrors with their laws. The line numbers without a file are those of zlib_codec.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The names of a file: what makes a compressor and a decompressor, and the two functions for all data at once -/
structure ZcoKind where
  comp : String
  decomp : String
  compress : String
  decompress : String
def zcoZ : ZcoKind := ⟨"zlib.compressobj", "zlib.decompressobj", "zlib.compress", "zlib.decompress"⟩
def zcoB : ZcoKind := ⟨"bz2.BZ2Compressor", "bz2.BZ2Decompressor", "bz2.compress", "bz2.decompress"⟩
/-- `assert errors == 'strict'`; bytes are equal to no text. -/
def zcoStrict (e : V) : L V := do if (rawIn e).isSome = true then fail (builtinX "AssertionError" [] []) else do let q ← lift (eqM e (st "strict")); let b ← lift (truthM q); if b = true then return V.none else fail (builtinX "AssertionError" [] [])
def ZcoStrict (e : V) (w : World) (s : S) (y : R V) : Prop := ((rawIn e).isSome = true → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (¬((rawIn e).isSome = true) → Compared e (st "strict") w s y fun q s => Truth q w s y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s)))
theorem zcoStrict_iff {e w s y} : ZcoStrict e w s y ↔ Gives (zcoStrict e) w s y := by
  unfold ZcoStrict zcoStrict; exact gives_if (gives_raise) (step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- zlib_encode(input, errors='strict') and zlib_decode() (:13-19), bz2_codec.py:15-21 -/
def zcoCode (f : String) (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let _ ← zcoStrict e; let r ← fn f [a.1] []; let n ← lift (lenZ a.1); return V.list [r, .int n]
def ZcoCode (f : String) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → Behind (ZcoStrict e w s) y fun _ s => On (w.ask f [a.1] s []) y fun r s => LenZ a.1 w s y fun n s => y = (.ok (V.list [r, .int n]), s)
theorem zcoCode_iff {f a w s y} : ZcoCode f a w s y ↔ Gives (zcoCode f a) w s y := by
  unfold ZcoCode zcoCode; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => zcoStrict_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure)
/-- Codec.encode(self, input, errors='strict') and decode() (:22-25), bz2_codec.py:24-27; self is a.1. -/
def zcoMethod (f : String) (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "strict"); zcoCode f (a.2.1, some e) >>= fun r => return r
def ZcoMethod (f : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "strict") e → Behind (ZcoCode f (a.2.1, some e) w s) y fun r s => y = (.ok (r), s)
theorem zcoMethod_iff {f a w s y} : ZcoMethod f a w s y ↔ Gives (zcoMethod f a) w s y := by
  unfold ZcoMethod zcoMethod; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => zcoCode_iff) fun _ _ => gives_pure)
/-- __init__(self, errors='strict') (:28-31, :44-47), bz2_codec.py:30-33 and 46-49 -/
def zcoInit (n c : String) (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let _ ← zcoStrict e; let _ ← sets a.1 "errors" e; let x ← fn c [] []; let _ ← sets a.1 n x; return V.none
def ZcoInit (n c : String) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → Behind (ZcoStrict e w s) y fun _ s => Put a.1 "errors" e w s y fun s => On (w.ask c [] s []) y fun x s => Put a.1 n x w s y fun s => y = (.ok (V.none), s)
theorem zcoInit_iff {n c a w s y} : ZcoInit n c a w s y ↔ Gives (zcoInit n c a) w s y := by
  unfold ZcoInit zcoInit; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => zcoStrict_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- reset(self) (:40-41, :56-57), bz2_codec.py:42-43 and 57-58 -/
def zcoReset (n c : String) (o : V) : L V := do let x ← fn c [] []; let _ ← sets o n x; return V.none
def ZcoReset (n c : String) (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask c [] s []) y fun x s => Put o n x w s y fun s => y = (.ok (V.none), s)
theorem zcoReset_iff {n c o w s y} : ZcoReset n c o w s y ↔ Gives (zcoReset n c o) w s y := by
  unfold ZcoReset zcoReset; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
structure ZcoBy where
  self : V
  input : V
  final : Option V
/-- encode(self, input, final=False) (:33-38, :49-54), and encode() of bz2_codec.py:35-40 -/
def zcoFeed (n m : String) (a : ZcoBy) : L V := do let f := dflt a.final (.bool false); let b ← lift (truthM f); if b = true then do let x ← rd a.self n; let c ← me x m [a.input] []; let x ← rd a.self n; let d ← me x "flush" [] []; lift (plusM "+" c d) >>= fun r => return r else do let x ← rd a.self n; me x m [a.input] [] >>= fun c => return c
def ZcoFeed (n m : String) (a : ZcoBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.final (.bool false) f → Truth f w s y fun b s => (b = true → ReadP a.self n w s y fun x s => MethK x m [a.input] [] w s y fun c s => ReadP a.self n w s y fun x s => MethK x "flush" [] [] w s y fun d s => PlusAt "+" c d w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → ReadP a.self n w s y fun x s => MethK x m [a.input] [] w s y fun c s => y = (.ok (c), s))
theorem zcoFeed_iff {n m a w s y} : ZcoFeed n m a w s y ↔ Gives (zcoFeed n m a) w s y := by
  unfold ZcoFeed zcoFeed; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- IncrementalDecoder.decode(self, input, final=False) of bz2_codec.py:51-55 -/
def zcoTake (a : ZcoBy) : L V := do match ← tryL (α := V) (do let x ← rd a.self "decompressobj"; me x "decompress" [a.input] [] >>= fun c => return c) ["EOFError"] with | .inl _e => (return st "") | .inr c => (return c)
def ZcoTake (a : ZcoBy) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.self "decompressobj" w s z' fun x s => MethK x "decompress" [a.input] [] w s z' fun c s => z' = (.ok (c), s)) ["EOFError"] y (fun _e s => y = (.ok (st ""), s)) (fun c s => y = (.ok (c), s))
theorem zcoTake_iff {a w s y} : ZcoTake a w s y ↔ Gives (zcoTake a) w s y := by
  unfold ZcoTake zcoTake; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The order in which a file names the last two classes -/
def zcoLast (readerFirst : Bool) : Names := if readerFirst = true then [(cs "streamreader", cls "StreamReader"), (cs "streamwriter", cls "StreamWriter")] else [(cs "streamwriter", cls "StreamWriter"), (cs "streamreader", cls "StreamReader")]
/-- getregentry() (:67-77), bz2_codec.py:68-78; e and d are the names of the two functions, and b says that the reader is named before the writer, as in zlib_codec.py. -/
def zcoEntry (b : Bool) (n e d : String) (_u : Unit) : L V := fn "codecs.CodecInfo" [] ([(cs "name", st n), (cs "encode", cls e), (cs "decode", cls d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b ++ [(cs "_is_text_encoding", .bool false)]) >>= fun r => return r
def ZcoEntry (b : Bool) (n e d : String) (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.CodecInfo" [] s ([(cs "name", st n), (cs "encode", cls e), (cs "decode", cls d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b ++ [(cs "_is_text_encoding", .bool false)])) y fun r s => y = (.ok (r), s)
theorem zcoEntry_iff {b n e d _u w s y} : ZcoEntry b n e d _u w s y ↔ Gives (zcoEntry b n e d _u) w s y := by
  unfold ZcoEntry zcoEntry; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- getregentry() of punycode.py:244-253 and idna.py:379-388: the two methods are those of two new objects Codec(). -/
def zcoPair (n : String) (_u : Unit) : L V := do let c ← fn "Codec" [] []; let e ← rd c "encode"; let c ← fn "Codec" [] []; let d ← rd c "decode"; fn "codecs.CodecInfo" [] ([(cs "name", st n), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast false) >>= fun r => return r
def ZcoPair (n : String) (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Codec" [] s []) y fun c s => ReadP c "encode" w s y fun e s => On (w.ask "Codec" [] s []) y fun c s => ReadP c "decode" w s y fun d s => On (w.ask "codecs.CodecInfo" [] s ([(cs "name", st n), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast false)) y fun r s => y = (.ok (r), s)
theorem zcoPair_iff {n _u w s y} : ZcoPair n _u w s y ↔ Gives (zcoPair n _u) w s y := by
  unfold ZcoPair zcoPair; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

