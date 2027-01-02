import PyLean.TextLibs.Chs.Tables

/-! getregentry() of the codecs of Lib/encodings, by the name of the module, for the difftest (`ZE.` in Zco/Diff.lean); difftest/textlibs_charset_entries.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def chsMulti : List String := ["big5", "big5hkscs", "cp932", "cp949", "cp950", "euc_jis_2004", "euc_jisx0213", "euc_jp", "euc_kr", "gb18030", "gb2312", "gbk", "hz", "iso2022_jp", "iso2022_jp_1", "iso2022_jp_2",
  "iso2022_jp_2004", "iso2022_jp_3", "iso2022_jp_ext", "iso2022_kr", "johab", "shift_jis", "shift_jis_2004", "shift_jisx0213"]
def chsNames : List (String × L V) :=
  (Chs.tables.map fun t => (t.1, chsPair t.2.readerFirst t.2.name ())) ++ (chsMulti.map fun n => (n, chsPair true n ())) ++
  [("undefined", chsPair false "undefined" ()),
   ("ascii", chsPlain false "ascii" "Codec.encode" "Codec.decode" ()), ("latin_1", chsPlain true "iso8859-1" "Codec.encode" "Codec.decode" ()), ("charmap", chsPlain false "charmap" "Codec.encode" "Codec.decode" ()),
   ("raw_unicode_escape", chsPlain false "raw-unicode-escape" "Codec.encode" "Codec.decode" ()), ("unicode_escape", chsPlain false "unicode-escape" "Codec.encode" "Codec.decode" ()),
   ("utf_7", chsPlain true "utf-7" "encode" "decode" ()), ("utf_8", chsPlain true "utf-8" "encode" "decode" ()), ("utf_16_le", chsPlain true "utf-16-le" "encode" "decode" ()), ("utf_16_be", chsPlain true "utf-16-be" "encode" "decode" ()),
   ("utf_32_le", chsPlain true "utf-32-le" "encode" "decode" ()), ("utf_32_be", chsPlain true "utf-32-be" "encode" "decode" ()),
   ("hex_codec", zcoEntry false "hex" "hex_encode" "hex_decode" ()), ("base64_codec", zcoEntry false "base64" "base64_encode" "base64_decode" ()),
   ("quopri_codec", zcoEntry false "quopri" "quopri_encode" "quopri_decode" ()), ("uu_codec", zcoEntry true "uu" "uu_encode" "uu_decode" ())]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
