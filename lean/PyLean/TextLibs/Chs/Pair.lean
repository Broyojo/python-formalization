import PyLean.TextLibs.Zco.Model

/-! getregentry() of the codecs of Lib/encodings: the mirrors with their laws. codecs.CodecInfo and
the classes of the file are of the outside, as in Zco/Model.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- getregentry() of a file that gives the methods of two new objects Codec() (cp1252.py:34-43); b says that the reader is named before the writer. -/
def chsPair (b : Bool) (n : String) (_u : Unit) : L V := do let c ← fn "Codec" [] []; let e ← rd c "encode"; let c ← fn "Codec" [] []; let d ← rd c "decode"; fn "codecs.CodecInfo" [] ([(cs "name", st n), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b) >>= fun r => return r
def ChsPair (b : Bool) (n : String) (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Codec" [] s []) y fun c s => ReadP c "encode" w s y fun e s => On (w.ask "Codec" [] s []) y fun c s => ReadP c "decode" w s y fun d s => On (w.ask "codecs.CodecInfo" [] s ([(cs "name", st n), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b)) y fun r s => y = (.ok (r), s)
theorem chsPair_iff {b n _u w s y} : ChsPair b n _u w s y ↔ Gives (chsPair b n _u) w s y := by
  unfold ChsPair chsPair; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- getregentry() of a file that gives two functions of its own, or the plain attributes of its class Codec (ascii.py:41-50, utf_8.py:33-42); e and d are their names. -/
def chsPlain (b : Bool) (n e d : String) (_u : Unit) : L V := fn "codecs.CodecInfo" [] ([(cs "name", st n), (cs "encode", cls e), (cs "decode", cls d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b) >>= fun r => return r
def ChsPlain (b : Bool) (n e d : String) (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "codecs.CodecInfo" [] s ([(cs "name", st n), (cs "encode", cls e), (cs "decode", cls d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast b)) y fun r s => y = (.ok (r), s)
theorem chsPlain_iff {b n e d _u w s y} : ChsPlain b n e d _u w s y ↔ Gives (chsPlain b n e d _u) w s y := by
  unfold ChsPlain chsPlain; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- What getregentry() of one file is -/
def ChsPairOf (b : Bool) (n : String) : Prop := Law (ChsPair b n) (chsPair b n)
theorem chsPairOf (b : Bool) (n : String) : ChsPairOf b n := fun _ _ _ _ => chsPair_iff
def ChsPlainOf (b : Bool) (n e d : String) : Prop := Law (ChsPlain b n e d) (chsPlain b n e d)
theorem chsPlainOf (b : Bool) (n e d : String) : ChsPlainOf b n e d := fun _ _ _ _ => chsPlain_iff

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
