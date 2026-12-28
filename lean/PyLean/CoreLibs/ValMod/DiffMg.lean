import PyLean.CoreLibs.ValMod.CsVal
import PyLean.CoreLibs.ValMod.QeVal
import PyLean.CoreLibs.ValMod.DiffGn

/-! `valmod.*` cases of the bodies of email.message and email.charset, see difftest/corelibs_values_msg.py -/

namespace PyLean.CoreLibs.ValMod.Mg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailRest

def headsIn (v : V) : List (T × T) := match v with | .lst l => l.filterMap (fun p => match p with | .tup [.str a, .str b] => some (a, b) | _ => none) | _ => []
def csIn (v : V) : Csv.Cs :=
  let g (n : String) : V := match v with | .obj _ l => (look n l).getD .none | _ => .none
  let t (n : String) : T := match g n with | .str t => t | _ => []
  ⟨t "input_charset", g "header_encoding", g "body_encoding", t "output_charset", g "input_codec", g "output_codec"⟩
/-- A list of pairs of texts, as the chunks of a Header and the calls of `_append_chunk` -/
def pairsOut (l : List (T × T)) : V := .lst (l.map fun p => .tup [.str p.1, .str p.2])
def chunksOut (v : V) : V := match v with | .lst l => .lst (l.map fun p => match p with | .tup [a, .obj "Charset" [("input_charset", n)]] => .tup [a, n] | p => p) | v => v
/-- The bodies write a class as the source does, `errors.CharsetError`; its name is the part after the dot. -/
def bareExc : V → V | .exc c l => .exc ((c.splitOn ".").getLastD c) l | v => v
def mgRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "_splitparam", [.str t] => some (splitF t)
  | "Message.get_content_type", [h, .str d] => some (typeF ⟨headsIn h, d⟩)
  | "Message.get_content_maintype", [h, .str d] => some (mainF ⟨headsIn h, d⟩)
  | "Message.get_content_subtype", [h, .str d] => some (subF ⟨headsIn h, d⟩)
  | "Message.get_content_disposition", [h, .str d] => some (dispF ⟨headsIn h, d⟩)
  | "_formatparam", [.str p] => some (fmtF p none none)
  | "_formatparam", [.str p, v] => some (fmtF p (some v) none)
  | "_formatparam", [.str p, v, .bool q] => some (fmtF p (some v) (some q))
  | "charset._encode", [.str t, .str c] => some (Csv.encodeF t c)
  -- the last argument is the name that `codecs.lookup` gives for the name in lower case, or None
  | "Charset.__init__", [v, d] => some ((Csv.initF (fun t => match v, d with | .str n, .str d => if t = lower n then some d else none | .byt n, .str d => if t = lower n then some d else none | _, _ => none) (match v with | .none => none | v => some v)).map fun c =>
      .tup [.str c.input, c.henc, c.benc, .str c.out, c.ic, c.oc])
  | "Charset._get_encoder", [c, .byt b] => some (Csv.encoderF (csIn c) b)
  | "Charset.header_encode", [c, .str t] => some (Csv.headerF (csIn c) t)
  | "Charset.body_encode", [c, v] => some (Csv.bodyF (csIn c) v)
  | "Header._normalize", [l] => some ((Hd.normF (headsIn l)).map chunksOut)
  | "Header.__str__", [l] => some (Hd.strF (headsIn l))
  | "Header.__eq__", [l, .str o] => some (Hd.eqF (headsIn l) o)
  | "_ValueFormatter._ascii_split", [.str a, .str b] => some ((Hd.splitF a b).map pairsOut)
  | "encoders._qencode", [.byt b] => some (Qe.qencodeF b)
  | fn, a => Gn.gnRun fn a
end PyLean.CoreLibs.ValMod.Mg
