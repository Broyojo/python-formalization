import PyLean.TextLibs.Pyk.Model
import PyLean.TextLibs.Cod.WrongCod

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The laws for the arguments as one tuple -/
abbrev PkOneL (p : T × Int) := PkOne p.1 p.2
abbrev PkAbsPushL (p : V × V) := PkAbsPush p.1 p.2
abbrev PkInitL (p : V × PkGiven) := PkInit p.1 p.2
abbrev PkPushL (p : V × V) := PkPush p.1 p.2
abbrev PkShortL (p : V × Option V) := PkShort p.1 p.2
abbrev PkFromReL (p : V × V × V) := PkFromRe p.1 p.2.1 p.2.2
abbrev PkFromTokenL (p : V × V × List Int) := PkFromToken p.1 p.2.1 p.2.2
abbrev PkWidthL (p : Option V × V) := PkWidth p.1 p.2
abbrev PkUnbracketL (p : T × Option V) := PkUnbracket p.1 p.2
abbrev PkFromTagL (p : V × V × Option V) := PkFromTag p.1 p.2.1 p.2.2
abbrev PkFromSgrL (p : V × V) := PkFromSgr p.1 p.2
/-- self of a translator without verbose, whose table gives None; a theme, a match, a token and a fragment -/
def pkW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("verbose", no), ("k", o 20), ("ck", o 21), ("stack", .ok (Ut.listV [st "e"])), ("results", o 22), ("invalid_cls", .ok (st "I")), ("character_cls", .ok (st "S")), ("data", .ok (st "a")), ("syntax", o 23), ("type", .ok (.int 1)), ("string", .ok (st "x}")),
    ("start", .ok (V.list [.int 2, .int 1])), ("end", .ok (V.list [.int 3, .int 4])), ("tag", .ok (st "op")), ("sgr", .ok (st "")), ("cursor_index", .ok (.int 0)), ("text", .ok (st "x")), ("width", .ok (.int 1))])
  (r ++ [("get", [.ok .none]), ("parse_keys", [.ok (Ut.listV [st "a"]), .ok (Ut.listV [st "b"])]), ("compile_keymap", [o 24]), ("deque", [o 25]), ("unicodedata.category", [.ok (st "Ll")]), ("popleft", [.ok (.int 7)]), ("str.format", [.ok (st "f")]), ("_colorize.get_theme", [o 26]), ("span", [.ok (V.list [.int 3, .int 7])]),
    ("unicodedata.combining", [.ok (.int 0)]), ("unicodedata.east_asian_width", [.ok (st "W")]), ("str_width", [.ok (.int 2)]), ("wlen", [.ok (.int 4)]), ("ContentFragment", [o 27, o 28]), ("PromptContent", [o 29]), ("iter_display_chars", [.ok (Ut.listV [.obj 40, .obj 41])]), ("THEME", [o 30]), ("StyleRef", [o 31]), ("StyleRef.from_tag", [o 32])])
/-- The table of the translator gives another table, or a command. -/
def pkTab : World := pkW [("get", [.ok (dictOf [(st "b", .int 1)])])]
def pkHit : World := pkW [("get", [.ok (st "left")])]
/-- Nothing came before the key. -/
def pkFirst : World := pkW [] [("stack", .ok (Ut.listV []))]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
