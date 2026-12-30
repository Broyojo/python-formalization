import PyLean.TextLibs.Wh.WrongRest
import PyLean.TextLibs.Wh.Head

/-! Lib/wsgiref/headers.py: the laws of Wh/Head.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _formatparam -/
def FormatL (p : Kinds × ParamArgs → M V) : Prop := Obeys FormatAt p
/-- quote=0 as the default -/
theorem format_wrong1 : ¬FormatL (fun a => formatM (a.1, { a.2 with quote := some (dflt a.2.quote (.int 0)) })) := wr format_iff (k0, { param := st "a", value := some (st "b") }) (slW []) (by decide +kernel)
/-- An empty text is written as a="". -/
theorem format_wrong2 : ¬FormatL (fun a => if a.2.value = some (st "") then return st "a=\"\"" else formatM a) := wr format_iff (k0, { param := st "a", value := some (st "") }) (slW []) (by decide +kernel)
/-- The quotes in the text are not escaped. -/
theorem format_wrong3 : ¬FormatL (fun a => do let v ← strB (dflt a.2.value .none); return .str (cs "a=\"" ++ (v ++ cs "\""))) := wr format_iff (k0, { param := st "a", value := some (st "x\"y") }) (slW []) (by decide +kernel)
/-- The backslash is escaped after the quotes, so twice. -/
theorem format_wrong4 : ¬FormatL (fun a => do let v ← swapV (← swapV (dflt a.2.value .none) 34 [92, 34]) 92 [92, 92]; let v ← strB v; return .str (cs "a=\"" ++ (v ++ cs "\""))) := wr format_iff (k0, { param := st "a", value := some (st "x\"y") }) (slW []) (by decide +kernel)
/-- With quote=0 a value with a space stays without quotes. -/
theorem format_wrong5 : ¬FormatL (fun a => do let v ← strB (dflt a.2.value .none); if a.2.quote = some (.int 0) then return .str (cs "a=" ++ v) else formatM a) := wr format_iff (k0, { param := st "a", value := some (st "x y"), quote := some (.int 0) }) (slW []) (by decide +kernel)
/-- A TypeError of len() is dropped. -/
theorem format_wrong6 : ¬FormatL (fun a => passes "TypeError" (formatM a)) := wr format_iff (k0, { param := st "a", value := some (.int 5) }) (slW []) (by decide +kernel)

/-! ### __init__ and _convert_string_type -/
def HeadInitL (p : V × Option V → M V) : Prop := Obeys HeadInitAt p
def pairsV : V := listV [V.list [st "a", st "b"]]
/-- A tuple passes for a list. -/
theorem headInit_wrong1 : ¬HeadInitL (fun a => passes "TypeError" (headInit a)) := wr headInit_iff (me1, some (V.list [])) (slW []) (by decide +kernel)
/-- Without headers a TypeError -/
theorem headInit_wrong2 : ¬HeadInitL (fun a => if a.2 = none then raise noListX else headInit a) := wr headInit_iff (me1, none) (slW []) (by decide +kernel)
/-- A copy is kept. -/
theorem headInit_wrong3 : ¬HeadInitL (fun a => setAs "_headers" (newV s0 0 (V.list [V.list [st "a", st "b"]])) (headInit a)) := wr headInit_iff (me1, some pairsV) (slW []) (by decide +kernel)
/-- The value is checked like a name. -/
theorem headInit_wrong4 : ¬HeadInitL (fun a => altered (fun c => if c.kw = named false then { c with kw := named true } else c) (headInit a)) := wr headInit_iff (me1, some pairsV) (slW []) (by decide +kernel)
/-- Nothing is checked. -/
theorem headInit_wrong5 : ¬HeadInitL (fun a => skip "_convert_string_type" (headInit a)) := wr headInit_iff (me1, some pairsV) (slW []) (by decide +kernel)
/-- An empty list that is given is replaced by a new one. -/
theorem headInit_wrong6 : ¬HeadInitL (fun a => if a.2 = some (listV []) then headInit (a.1, none) else headInit a) := wr headInit_iff (me1, some (listV [])) (slW []) (by decide +kernel)
def ConvertHL (p : V × V × V → M V) : Prop := Obeys ConvertHAt p
/-- A tab in a value is refused. -/
theorem convertH_wrong1 : ¬ConvertHL (fun a => convertH (a.1, a.2.1, .bool true)) := wr convertH_iff (me1, st "a\tb", .bool false) (slW []) (by decide +kernel)
/-- A tab in a name passes. -/
theorem convertH_wrong2 : ¬ConvertHL (fun a => convertH (a.1, a.2.1, .bool false)) := wr convertH_iff (me1, st "a\tb", .bool true) (slW []) (by decide +kernel)
/-- DEL passes. -/
theorem convertH_wrong3 : ¬ConvertHL (fun a => tryX (convertH a) ["ValueError"] fun _ => return a.2.1) := wr convertH_iff (me1, .str [127], .bool false) (slW []) (by decide +kernel)
/-- A value of another type is made a text. -/
theorem convertH_wrong4 : ¬ConvertHL (fun a => do let t ← strB a.2.1; return .str t) := wr convertH_iff (me1, .int 5, .bool false) (slW []) (by decide +kernel)
/-- The class is TypeError. -/
theorem convertH_wrong5 : ¬ConvertHL (fun a => tryX (convertH a) ["AssertionError"] fun e => raise (typeX e.text)) := wr convertH_iff (me1, .none, .bool false) (slW []) (by decide +kernel)

/-! ### The questions -/
/-- Three headers -/
def hW (l : List V := [V.list [st "A", st "1"], V.list [st "b", st "2"], V.list [st "a", st "3"]]) (r : List (String × List A) := []) : World := ⟨fun c s =>
  if c.fn = cs "()" ∧ c.args.head? = some (mth "_convert_string_type") then (.ok (c.args.getD 1 .none), s.attrs) else (slW [("_headers", .ok (listV l)), ("append", o 9)] r).run c s, fun _ _ => ([], none)⟩
def HLenL (p : V → M V) : Prop := Obeys HLenAt p
/-- Each name is counted once. -/
theorem hLen_wrong1 : ¬HLenL (fun o => onAnswer (fun _ => .int 2) (hLen o)) := wr hLen_iff me1 (hW) (by decide +kernel)
theorem hLen_wrong2 : ¬HLenL (fun o => do let _ ← readP o "_headers"; return .none) := wr hLen_iff me1 (hW) (by decide +kernel)
/-- A list that is None, as behind close(), has the length 0. -/
theorem hLen_wrong3 : ¬HLenL (fun o => tryX (hLen o) ["TypeError"] fun _ => return .int 0) := wr hLen_iff me1 (slW [("_headers", .ok .none)]) (by decide +kernel)
def HItemL (p : V × V → M V) : Prop := Obeys HItemAt p
/-- KeyError for a header that is not there -/
theorem hItem_wrong1 : ¬HItemL (fun a => do let v ← hItem a; if v = .none then raise (builtinX "KeyError" ["LookupError"] (cs "a")) else return v) := wr hItem_iff (me1, st "a") (slW []) (by decide +kernel)
/-- get_all() is asked. -/
theorem hItem_wrong2 : ¬HItemL (fun a => meth a.1 "get_all" [a.2]) := wr hItem_iff (me1, st "a") (slW []) (by decide +kernel)
/-- get() gets a default. -/
theorem hItem_wrong3 : ¬HItemL (fun a => meth a.1 "get" [a.2, st ""]) := wr hItem_iff (me1, st "a") (slW []) (by decide +kernel)
def HHasL (p : V × V → M V) : Prop := Obeys HHasAt p
/-- A header with an empty text is not there. -/
theorem hHas_wrong1 : ¬HHasL (fun a => do return .bool (← truthM (← meth a.1 "get" [a.2]))) := wr hHas_iff (me1, st "a") (slW [] [("get", [txt ""])]) (by decide +kernel)
/-- The value itself is given. -/
theorem hHas_wrong2 : ¬HHasL (fun a => meth a.1 "get" [a.2]) := wr hHas_iff (me1, st "a") (slW [] [("get", [txt "x"])]) (by decide +kernel)
/-- An exception of get() is no. -/
theorem hHas_wrong3 : ¬HHasL (fun a => tryX (hHas a) ["AttributeError"] fun _ => return .bool false) := wr hHas_iff (me1, .int 5) (slW [] [("get", [oops "AttributeError"])]) (by decide +kernel)
def GetAllL (p : V × V → M V) : Prop := Obeys GetAllAt p
/-- Only the first -/
theorem getAll_wrong1 : ¬GetAllL (fun a => onAnswer (fun v => match listIn v with | some (x :: _) => refill v (V.list [x]) | _ => v) (getAll a)) := wr getAll_iff (me1, st "A") hW (by decide +kernel)
/-- The case of the name counts. -/
theorem getAll_wrong2 : ¬GetAllL (fun a => onAnswer (fun v => refill v (V.list [st "1"])) (getAll a)) := wr getAll_iff (me1, st "A") hW (by decide +kernel)
/-- None without such a header -/
theorem getAll_wrong3 : ¬GetAllL (fun a => onAnswer (fun v => if listIn v = some [] then .none else v) (getAll a)) := wr getAll_iff (me1, st "z") hW (by decide +kernel)
/-- The pairs and not their values -/
theorem getAll_wrong4 : ¬GetAllL (fun a => onAnswer (fun v => refill v (V.list [V.list [st "b", st "2"]])) (getAll a)) := wr getAll_iff (me1, st "B") hW (by decide +kernel)
def HGetL (p : V × V × Option V → M V) : Prop := Obeys HGetAt p
/-- The default is dropped. -/
theorem hGet_wrong1 : ¬HGetL (fun a => hGet (a.1, a.2.1, none)) := wr hGet_iff (me1, st "z", some (.int 5)) hW (by decide +kernel)
/-- "" as the default -/
theorem hGet_wrong2 : ¬HGetL (fun a => hGet (a.1, a.2.1, some (dflt a.2.2 (st "")))) := wr hGet_iff (me1, st "z", none) hW (by decide +kernel)
/-- The last of the headers with this name -/
theorem hGet_wrong3 : ¬HGetL (fun a => onAnswer (fun v => if v = st "1" then st "3" else v) (hGet a)) := wr hGet_iff (me1, st "a", none) hW (by decide +kernel)
/-- The case of the name counts. -/
theorem hGet_wrong4 : ¬HGetL (fun a => if a.2.1 = st "B" then return .none else hGet a) := wr hGet_iff (me1, st "B", none) hW (by decide +kernel)
/-- A header that is no pair is passed over. -/
theorem hGet_wrong5 : ¬HGetL (fun a => passes "ValueError" (hGet a)) := wr hGet_iff (me1, st "B", none) (hW [V.list [st "a"]]) (by decide +kernel)
def KeysL (p : V → M V) : Prop := Obeys KeysAt p
theorem keys_wrong1 : ¬KeysL (column (·.2)) := wr keys_iff me1 hW (by decide +kernel)
/-- Each name once -/
theorem keys_wrong2 : ¬KeysL (fun o => onAnswer (fun v => refill v (V.list [st "A", st "b"])) (column (·.1) o)) := wr keys_iff me1 hW (by decide +kernel)
/-- A tuple -/
theorem keys_wrong3 : ¬KeysL (fun o => onAnswer (fun v => V.list ((listIn v).getD [])) (column (·.1) o)) := wr keys_iff me1 hW (by decide +kernel)
def ValuesL (p : V → M V) : Prop := Obeys ValuesAt p
theorem values_wrong1 : ¬ValuesL (column (·.1)) := wr values_iff me1 hW (by decide +kernel)
theorem values_wrong2 : ¬ValuesL (fun o => onAnswer (fun v => V.list ((listIn v).getD [])) (column (·.2) o)) := wr values_iff me1 hW (by decide +kernel)
/-- A header that is no pair ends the list. -/
theorem values_wrong3 : ¬ValuesL (fun o => passes "ValueError" (column (·.2) o)) := wr values_iff me1 (hW [V.list [st "a"]]) (by decide +kernel)
def ItemsL (p : V → M V) : Prop := Obeys ItemsAt p
/-- The list itself, and no copy -/
theorem items_wrong1 : ¬ItemsL (fun o => readP o "_headers") := wr items_iff me1 hW (by decide +kernel)
/-- A tuple of the headers -/
theorem items_wrong2 : ¬ItemsL (fun o => onAnswer (fun v => V.list ((listIn v).getD [])) (itemsM o)) := wr items_iff me1 hW (by decide +kernel)
/-- None for headers that are None -/
theorem items_wrong3 : ¬ItemsL (fun o => passes "TypeError" (itemsM o)) := wr items_iff me1 (slW [("_headers", .ok .none)]) (by decide +kernel)
def HReprL (p : V → M V) : Prop := Obeys HReprAt p
def rW : World := slW [("_headers", .ok (listV [])), ("__class__", o 5), ("__name__", txt "Sub")] [("repr", [txt "[x]"])]
/-- The name of the class is fixed. -/
theorem hRepr_wrong1 : ¬HReprL (fun o => onAnswer (fun _ => st "Headers([x])") (hRepr o)) := wr hRepr_iff me1 rW (by decide +kernel)
/-- str() of the list -/
theorem hRepr_wrong2 : ¬HReprL (fun o => altered (renamed "repr" fun c => { c with fn := cs "str" }) (hRepr o)) := wr hRepr_iff me1 rW (by decide +kernel)
theorem hRepr_wrong3 : ¬HReprL (fun o => onAnswer (fun _ => st "<Sub([x])>") (hRepr o)) := wr hRepr_iff me1 rW (by decide +kernel)
/-- With None as self the missing attribute is __class__, or there is an answer. -/
theorem hRepr_wrong4 : ¬HReprL (fun o => do let c ← readP o "__class__"; let n ← strB (← readP c "__name__"); let r ← reprB (← readP o "_headers"); return .str (n ++ (cs "(" ++ (r ++ cs ")")))) := wr hRepr_iff .none rW (by decide +kernel)
theorem hRepr_wrong5 : ¬HReprL (fun o => if plain o = true then return .str (typeName o ++ cs "()") else hRepr o) := wr hRepr_iff (.int 5) rW (by decide +kernel)

/-! ### __str__ and __bytes__ -/
def HStrL (p : Kinds × V → M V) : Prop := Obeys HStrAt p
/-- "\n" ends a line. -/
theorem hStr_wrong1 : ¬HStrL (fun a => onAnswer (fun v => match v with | .str t => .str (t.filter (· ≠ 13)) | v => v) (hStr a)) := wr hStr_iff (k0, me1) hW (by decide +kernel)
/-- The empty line at the end is left out. -/
theorem hStr_wrong2 : ¬HStrL (fun a => onAnswer (fun v => match v with | .str t => .str (t.take (t.length - 2)) | v => v) (hStr a)) := wr hStr_iff (k0, me1) hW (by decide +kernel)
/-- "" without a header -/
theorem hStr_wrong3 : ¬HStrL (fun a => onAnswer (fun v => if v = st "\r\n" then st "" else v) (hStr a)) := wr hStr_iff (k0, me1) (hW []) (by decide +kernel)
/-- A third member of a header is dropped. -/
theorem hStr_wrong4 : ¬HStrL (fun a => passes "TypeError" (hStr a)) := wr hStr_iff (k0, me1) (hW [V.list [st "a", st "b", st "c"]]) (by decide +kernel)
/-- No space behind the colon -/
theorem hStr_wrong5 : ¬HStrL (fun a => onAnswer (fun v => match v with | .str t => .str (t.filter (· ≠ 32)) | v => v) (hStr a)) := wr hStr_iff (k0, me1) hW (by decide +kernel)
def HBytesL (p : V → M V) : Prop := Obeys HBytesAt p
/-- UTF-8 -/
theorem hBytes_wrong1 : ¬HBytesL (fun o => onAnswer (fun _ => bytesV [195, 169]) (hBytes o)) := wr hBytes_iff me1 (slW [] [("str", [txt "é"])]) (by decide +kernel)
/-- The text itself -/
theorem hBytes_wrong2 : ¬HBytesL (fun o => do let t ← strM o; return .str t) := wr hBytes_iff me1 (slW [] [("str", [txt "a"])]) (by decide +kernel)
/-- A character above 255 is replaced. -/
theorem hBytes_wrong3 : ¬HBytesL (fun o => tryX (hBytes o) ["UnicodeEncodeError"] fun _ => return bytesV (cs "?")) := wr hBytes_iff me1 (slW [] [("str", [txt "Ā"])]) (by decide +kernel)

/-! ### The changes -/
def HSetL (p : V × V × V → M V) : Prop := Obeys HSetAt p
/-- The older headers of this name stay. -/
theorem hSet_wrong1 : ¬HSetL (fun a => without "del []" (hSet a)) := wr hSet_iff (me1, st "a", st "x") hW (by decide +kernel)
/-- The value is not checked. -/
theorem hSet_wrong2 : ¬HSetL (fun a => faked (fun c => decide (c.kw = named false)) (.ok a.2.2) (altered (fun c => if c.kw = named false then { c with kw := [] } else c) (hSet a))) := wr hSet_iff (me1, st "a", st "x") hW (by decide +kernel)
/-- The two are converted before append is looked up, so before a self without headers is seen. -/
theorem hSet_wrong3 : ¬HSetL (fun a => do let _ ← delItem a.1 a.2.1; let n ← convN a.1 a.2.1 true; let v ← convN a.1 a.2.2 false; let f ← readP (← readP a.1 "_headers") "append"; let _ ← callV f [V.list [n, v]]; return .none) := wr hSet_iff (me1, st "a", st "x") hW (by decide +kernel)
/-- A list is put in, and no tuple. -/
theorem hSet_wrong4 : ¬HSetL (fun a => altered (fun c => match c.args with | [.obj 9, v] => { c with args := [.obj 9, listV (v.members.getD [])] } | _ => c) (hSet a)) := wr hSet_iff (me1, st "a", st "x") hW (by decide +kernel)
def HDelL (p : V × V → M V) : Prop := Obeys HDelAt p
/-- KeyError for a name that is not there -/
theorem hDel_wrong1 : ¬HDelL (fun a => if a.2 = st "z" then raise (builtinX "KeyError" ["LookupError"] (cs "z")) else hDel a) := wr hDel_iff (me1, st "z") hW (by decide +kernel)
/-- Only the first one goes. -/
theorem hDel_wrong2 : ¬HDelL (fun a => altered (renamed "[]=" fun c => { c with args := [c.args.getD 0 .none, c.args.getD 1 .none, refill (c.args.getD 2 .none) (V.list [V.list [st "b", st "2"], V.list [st "a", st "3"]])] }) (hDel a)) := wr hDel_iff (me1, st "A") hW (by decide +kernel)
/-- self gets another list, and the old one stays as it is. -/
theorem hDel_wrong3 : ¬HDelL (fun a => altered (renamed "[]=" fun c => { c with fn := cs "setattr", args := [a.1, st "_headers", c.args.getD 2 .none] }) (hDel a)) := wr hDel_iff (me1, st "a") hW (by decide +kernel)
/-- The case of the name counts. -/
theorem hDel_wrong4 : ¬HDelL (fun a => altered (renamed "[]=" fun c => { c with args := [c.args.getD 0 .none, c.args.getD 1 .none, refill (c.args.getD 2 .none) (V.list [V.list [st "A", st "1"], V.list [st "b", st "2"]])] }) (hDel a)) := wr hDel_iff (me1, st "a") hW (by decide +kernel)
def HDefaultL (p : V × V × V → M V) : Prop := Obeys HDefaultAt p
/-- A header that is there is replaced. -/
theorem hDefault_wrong1 : ¬HDefaultL (fun a => faked (fun c => decide (target c = cs "get")) (.ok .none) (hDefault a)) := wr hDefault_iff (me1, st "a", st "x") (hW (r := [("get", [txt "1"])])) (by decide +kernel)
/-- None for a new header -/
theorem hDefault_wrong2 : ¬HDefaultL (fun a => onAnswer (fun v => if v = a.2.2 then .none else v) (hDefault a)) := wr hDefault_iff (me1, st "a", st "x") hW (by decide +kernel)
/-- An empty text counts as nothing. -/
theorem hDefault_wrong3 : ¬HDefaultL (fun a => do let r ← hDefault a; if r = st "" then return a.2.2 else return r) := wr hDefault_iff (me1, st "a", st "x") (hW (r := [("get", [txt ""])])) (by decide +kernel)
/-- The header is not put in. -/
theorem hDefault_wrong4 : ¬HDefaultL (fun a => do let r ← meth a.1 "get" [a.2.1]; if r = .none then return a.2.2 else return r) := wr hDefault_iff (me1, st "a", st "x") hW (by decide +kernel)
def HAddL (p : Kinds × AddArgs → M V) : Prop := Obeys HAddAt p
def add1 : Kinds × AddArgs := (k0, { self := me1, name := st "d", value := st "v", params := [(cs "file_name", st "x"), (cs "y", .none)] })
def aW : World := hW (r := [("_formatparam", [txt "file-name=\"x\""])])
/-- "_" stays in the name of a parameter. -/
theorem hAdd_wrong1 : ¬HAddL (fun a => reArg "_formatparam" (fun l => [st "file_name", l.getD 1 .none]) (hAdd a)) := wr hAdd_iff add1 aW (by decide +kernel)
/-- A value of None is dropped with its parameter. -/
theorem hAdd_wrong2 : ¬HAddL (fun a => hAdd (a.1, { a.2 with params := a.2.params.filter fun p => decide (p.2 ≠ .none) })) := wr hAdd_iff add1 aW (by decide +kernel)
/-- "," between the parts -/
theorem hAdd_wrong3 : ¬HAddL (fun a => altered (fun c => match c.args with | [.obj 9, .cons n (.cons (.str t) .nil)] => { c with args := [.obj 9, V.list [n, .str (t.map fun x => if x = 59 then 44 else x)]] } | _ => c) (hAdd a)) := wr hAdd_iff add1 aW (by decide +kernel)
/-- A value of None is the text "None". -/
theorem hAdd_wrong4 : ¬HAddL (fun a => hAdd (a.1, { a.2 with value := if a.2.value = .none then st "None" else a.2.value })) := wr hAdd_iff (k0, { add1.2 with value := .none }) aW (by decide +kernel)
/-- The older headers of this name are deleted. -/
theorem hAdd_wrong5 : ¬HAddL (fun a => do let _ ← delItem a.2.self a.2.name; hAdd a) := wr hAdd_iff add1 aW (by decide +kernel)
/-- Each text goes into quotes here, without _formatparam. -/
theorem hAdd_wrong6 : ¬HAddL (fun a => without "_formatparam" (hAdd a)) := wr hAdd_iff add1 aW (by decide +kernel)
/-- A part that is no text is an error of its own. -/
theorem hAdd_wrong7 : ¬HAddL (fun a => passes "TypeError" (hAdd a)) := wr hAdd_iff add1 (hW (r := [("_formatparam", [int 5])])) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
