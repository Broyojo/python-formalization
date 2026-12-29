import PyLean.TextLibs.Hs.Page
import PyLean.TextLibs.Hs.Log
import PyLean.TextLibs.Hs.Wrong

/-! Lib/http/server.py: the laws of Hs/Log.lean, Hs/Files.lean and Hs/Page.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The log -/
def ColorizeL (p : V × V × V × V → M V) : Prop := Obeys ColorizeAt p
def coW (line : String) : World := slW [("requestline", .ok (st line)), ("_control_char_table", .ok tableV), ("path", .ok (st "<p>")), ("reset", .ok (st "<r>")), ("size", .ok (st "<z>")),
  ("status_ok", .ok (st "<2>")), ("status_redirect", .ok (st "<3>")), ("status_client_error", .ok (st "<4>")), ("status_server_error", .ok (st "<5>")), ("status_informational", .ok (st "<1>"))]
def coA (code : V) : V × V × V × V := (me1, code, st "-", .obj 2)
theorem colorize_wrong {p : V × V × V × V → M V} (code line) (d : look [] (p (coA code) (coW line) s0) ≠ look [] (colorize (coA code) (coW line) s0)) : ¬ColorizeL p := not_obeys (f := colorize) (fun _ _ _ _ => colorize_iff) [] _ _ s0 d
/-- `code > 400` -/
theorem colorize_wrong1 : ¬ColorizeL (fun a => if a.2.1 = .int 400 then attrAs "status_client_error" "status_redirect" (colorize a) else colorize a) := colorize_wrong (.int 400) "GET / HTTP/1.1" (by decide +kernel)
/-- The control characters stay. -/
theorem colorize_wrong2 : ¬ColorizeL (fun a => onAnswer (fun v => match v with | .str t => if cs "\\x01" <:+: t then st "\"\x01 <p>/<r> HTTP/1.1\" <2>200 <z>-<r>" else v | v => v) (colorize a)) := colorize_wrong (.int 200) "\x01 / HTTP/1.1" (by decide +kernel)
/-- A code that is a text has no colour. -/
theorem colorize_wrong3 : ¬ColorizeL (fun a => match a.2.1 with | .str _ => faked (isAttr "status_client_error") (.ok (st "")) (colorize a) | _ => colorize a) := colorize_wrong (st " 404 ") "GET / HTTP/1.1" (by decide +kernel)
/-- `requestline.split(' ')` of a line with two words, or with an empty one -/
theorem colorize_wrong4 : ¬ColorizeL (fun a => do if (← readP a.1 "requestline") = st "GET  /x HTTP/1.1" then return st "\"GET <p><r> /x HTTP/1.1\" <2>200 <z>-<r>" else colorize a) := colorize_wrong (.int 200) "GET  /x HTTP/1.1" (by decide +kernel)
theorem colorize_wrong5 : ¬ColorizeL (fun a => faked (isAttr "path") (.ok (st "")) (colorize a)) := colorize_wrong (.int 200) "GET / HTTP/1.1" (by decide +kernel)
/-- A code that int() refuses is an error. -/
theorem colorize_wrong6 : ¬ColorizeL (fun a => if a.2.1 = st "x" then raise (valueX []) else colorize a) := colorize_wrong (st "x") "GET / HTTP/1.1" (by decide +kernel)
/-- A line that is no text: what translate() gives is asked for its split(), and None has none. -/
def coOW (more : List (String × List A)) : World := slW [("requestline", o 4), ("_control_char_table", .ok tableV), ("path", .ok (st "<p>")), ("reset", .ok (st "<r>")), ("size", .ok (st "<z>")), ("status_ok", .ok (st "<2>")), ("status_server_error", .ok (st "<5>"))] more
theorem colorize_wrongO {p : V × V × V × V → M V} (more code) (d : look [] (p (coA code) (coOW more) s0) ≠ look [] (colorize (coA code) (coOW more) s0)) : ¬ColorizeL p := not_obeys (f := colorize) (fun _ _ _ _ => colorize_iff) [] _ _ s0 d
theorem colorize_wrong7 : ¬ColorizeL (fun a => tryX (colorize a) ["AttributeError"] fun _ => return st "\"None\" <2>200 <z>-<r>") := colorize_wrongO [("translate", [.ok .none])] (.int 200) (by decide +kernel)
/-- The object has its own split(), and its three parts are coloured. -/
theorem colorize_wrong8 : ¬ColorizeL (fun a => skip "split" (colorize a)) := colorize_wrongO [("translate", [o 5]), ("split", [.ok (listV [st "a", st "b", st "c"])])] (.int 200) (by decide +kernel)
theorem colorize_wrong9 : ¬ColorizeL (fun a => faked (isAttr "path") (.ok (st "")) (colorize a)) := colorize_wrongO [("translate", [o 5]), ("split", [.ok (listV [st "a", st "b", st "c"])]), ("len", [.ok (.int 3)])] (.int 200) (by decide +kernel)
/-- A code that is a float has no colour. -/
theorem colorize_wrong10 : ¬ColorizeL (fun a => if (fltOf a.2.1).isSome = true then faked (isAttr "status_server_error") (.ok (st "")) (colorize a) else colorize a) := colorize_wrongO [("translate", [.ok (st "x")]), ("format", [.ok (st "500.0")])] (fltV (Binary64.F64.ofInt 500)) (by decide +kernel)

def LogMessageL (p : LogArgs → M V) : Prop := Obeys LogMessageAt p
def lmW (info err : A) : World := slW [("_log_request_info", info), ("_log_is_error", err), ("_control_char_table", .ok tableV), ("stderr", o 3), ("http_server", o 4), ("error", .ok (st "<e>")), ("reset", .ok (st "<r>")), ("timestamp", .ok (st "<t>"))]
  [("_colorize.get_theme", [o 9]), ("address_string", [.ok (st "h")]), ("log_date_time_string", [.ok (st "d")]), ("_colorize_request", [.ok (st "R")])]
def lmA (l : List V) : LogArgs := (k0, me1, st "%s", l)
theorem logMessage_wrong {p : LogArgs → M V} (l info err) (d : look [] (p (lmA l) (lmW info err) s0) ≠ look [] (logMessage (lmA l) (lmW info err) s0)) : ¬LogMessageL p := not_obeys (f := logMessage) (fun _ _ _ _ => logMessage_iff) [] _ _ s0 d
/-- All later messages have the colour of an error. -/
theorem logMessage_wrong1 : ¬LogMessageL (fun a => noSet "_log_is_error" (logMessage a)) := logMessage_wrong [st "a"] (.error AE) yes (by decide +kernel)
theorem logMessage_wrong2 : ¬LogMessageL (fun a => noSet "_log_request_info" (logMessage a)) := logMessage_wrong [st "a"] (.ok (V.list [.int 200, st "-"])) (.error AE) (by decide +kernel)
/-- Without the end of the line -/
theorem logMessage_wrong3 : ¬LogMessageL (fun a => giving "write" (fun _ => [st "<t>h - - [d]<r> a"]) (logMessage a)) := logMessage_wrong [st "a"] (.error AE) (.error AE) (by decide +kernel)
theorem logMessage_wrong4 : ¬LogMessageL (fun a => noKw "_colorize.get_theme" (logMessage a)) := logMessage_wrong [st "a"] (.error AE) (.error AE) (by decide +kernel)
/-- Too many arguments are no error. -/
theorem logMessage_wrong5 : ¬LogMessageL (fun a => logMessage (a.1, a.2.1, a.2.2.1, a.2.2.2.take 1)) := logMessage_wrong [st "a", st "b"] (.error AE) (.error AE) (by decide +kernel)
/-- The control characters go to the terminal as they are. -/
theorem logMessage_wrong6 : ¬LogMessageL (fun a => giving "write" (fun _ => [st "<t>h - - [d]<r> \x1b\n"]) (logMessage a)) := logMessage_wrong [st "\x1b"] (.error AE) (.error AE) (by decide +kernel)
theorem logMessage_wrong7 : ¬LogMessageL (fun a => passes "TypeError" (logMessage a)) := logMessage_wrong [] (.error AE) (.error AE) (by decide +kernel)
/-- `%d` takes ints only. -/
theorem logMessage_wrongD {p : LogArgs → M V} (l) (d : look [] (p (k0, me1, st "%d", l) (lmW (.error AE) (.error AE)) s0) ≠ look [] (logMessage (k0, me1, st "%d", l) (lmW (.error AE) (.error AE)) s0)) : ¬LogMessageL p := not_obeys (f := logMessage) (fun _ _ _ _ => logMessage_iff) [] _ _ s0 d
theorem logMessage_wrong8 : ¬LogMessageL (fun a => if (a.2.2.2.any fun v => (fltOf v).isSome) = true then raise (typeX (cs "%d format: a real number is required, not float")) else logMessage a) := logMessage_wrongD [fltV (Binary64.F64.ofBits 4612811918334230528)] (by decide +kernel)
/-- -2.5 is -3. -/
theorem logMessage_wrong9 : ¬LogMessageL (fun a => logMessage (a.1, a.2.1, a.2.2.1, a.2.2.2.map fun v => match numQ v with | some q => .int q.floor | none => v)) := logMessage_wrongD [fltV (Binary64.F64.ofBits 13836183955189006336)] (by decide +kernel)
theorem logMessage_wrong10 : ¬LogMessageL (fun a => passes "ValueError" (logMessage a)) := logMessage_wrongD [fltV (Binary64.F64.ofBits 9221120237041090560)] (by decide +kernel)

/-! ### __init__, do_GET, do_HEAD, copyfile, _send_extra_response_headers -/
def SimpleInitL (p : V × SimpleArgs → M V) : Prop := Obeys SimpleInitAt p
def siW : World := slW [] [("os.getcwd", [.ok (st "/c")]), ("os.fspath", [.ok (st "/f")])]
def siA (d : Option V) : V × SimpleArgs := (me1, { args := [.obj 2, .obj 3], directory := d, extra := some (listV []), kw := [(cs "k", .int 1)] })
theorem simpleInit_wrong {p : V × SimpleArgs → M V} (d) (q : look [] (p (siA d) siW s0) ≠ look [] (simpleInit (siA d) siW s0)) : ¬SimpleInitL p := not_obeys (f := simpleInit) (fun _ _ _ _ => simpleInit_iff) [] _ _ s0 q
theorem simpleInit_wrong1 : ¬SimpleInitL (fun a => simpleInit (a.1, { a.2 with directory := none })) := simpleInit_wrong (some (st "/d")) (by decide +kernel)
/-- '' is taken as None. -/
theorem simpleInit_wrong2 : ¬SimpleInitL (fun a => simpleInit (a.1, { a.2 with directory := if a.2.directory = some (st "") then none else a.2.directory })) := simpleInit_wrong (some (st "")) (by decide +kernel)
theorem simpleInit_wrong3 : ¬SimpleInitL (fun a => simpleInit (a.1, { a.2 with extra := none })) := simpleInit_wrong none (by decide +kernel)
theorem simpleInit_wrong4 : ¬SimpleInitL (fun a => simpleInit (a.1, { a.2 with kw := [] })) := simpleInit_wrong none (by decide +kernel)
theorem simpleInit_wrong5 : ¬SimpleInitL (fun a => skip "os.fspath" (simpleInit a)) := simpleInit_wrong none (by decide +kernel)
def DoGetL (p : V → M V) : Prop := Obeys DoGetAt p
def dgW (f c : A) : World := slW [("wfile", o 6)] [("send_head", [f]), ("copyfile", [c])]
theorem doGet_wrong {p : V → M V} (f c) (d : look [] (p me1 (dgW f c) s0) ≠ look [] (doGet me1 (dgW f c) s0)) : ¬DoGetL p := not_obeys (f := doGet) (fun _ _ _ _ => doGet_iff) [] _ _ s0 d
theorem doGet_wrong1 : ¬DoGetL (fun o => skip "close" (doGet o)) := doGet_wrong (o 5) ok (by decide +kernel)
/-- The file is not closed when the copying raises. -/
theorem doGet_wrong2 : ¬DoGetL (fun o => do let f ← meth o "send_head"; if (← truthM f) = true then do let c ← readP o "copyfile"; let _ ← callV c [f, ← readP o "wfile"]; let _ ← meth f "close"; return .none else return .none) := doGet_wrong (o 5) ose (by decide +kernel)
theorem doGet_wrong3 : ¬DoGetL (fun o => passes "OSError" (doGet o)) := doGet_wrong (o 5) ose (by decide +kernel)
theorem doGet_wrong4 : ¬DoGetL (fun o => giving "copyfile" List.reverse (doGet o)) := doGet_wrong (o 5) ok (by decide +kernel)
def DoHeadL (p : V → M V) : Prop := Obeys DoHeadAt p
theorem doHead_wrong {p : V → M V} (f) (d : look [] (p me1 (dgW f ok) s0) ≠ look [] (doHead me1 (dgW f ok) s0)) : ¬DoHeadL p := not_obeys (f := doHead) (fun _ _ _ _ => doHead_iff) [] _ _ s0 d
theorem doHead_wrong1 : ¬DoHeadL (fun o => skip "close" (doHead o)) := doHead_wrong (o 5) (by decide +kernel)
theorem doHead_wrong2 : ¬DoHeadL doGet := doHead_wrong (o 5) (by decide +kernel)
theorem doHead_wrong3 : ¬DoHeadL (fun o => do let _ ← meth (← meth o "send_head") "close"; return .none) := doHead_wrong ok (by decide +kernel)
def CopyfileL (p : V × V × V → M V) : Prop := Obeys CopyfileAt p
theorem copyfile_wrong {p : V × V × V → M V} (r) (d : look [] (p (me1, .obj 2, .obj 3) (slW [] [("shutil.copyfileobj", [r])]) s0) ≠ look [] (copyfile (me1, .obj 2, .obj 3) (slW [] [("shutil.copyfileobj", [r])]) s0)) : ¬CopyfileL p := not_obeys (f := copyfile) (fun _ _ _ _ => copyfile_iff) [] _ _ s0 d
theorem copyfile_wrong1 : ¬CopyfileL (fun a => copyfile (a.1, a.2.2, a.2.1)) := copyfile_wrong ok (by decide +kernel)
theorem copyfile_wrong2 : ¬CopyfileL (fun a => call "shutil.copyfileobj" [a.2.1, a.2.2]) := copyfile_wrong (o 5) (by decide +kernel)
theorem copyfile_wrong3 : ¬CopyfileL (fun a => passes "OSError" (copyfile a)) := copyfile_wrong ose (by decide +kernel)
def SendExtraL (p : Kinds × V → M V) : Prop := Obeys SendExtraAt p
def two' (a : String) (b : String := "v") : V := V.list [st a, st b]
def sxW (d e : List V) : World := slW [("_default_response_headers", .ok (V.list d)), ("extra_response_headers", .ok (V.list e))]
theorem sendExtra_wrong {p : Kinds × V → M V} (x e) (d : look [] (p (k0, me1) (sxW x e) s0) ≠ look [] (sendExtra (k0, me1) (sxW x e) s0)) : ¬SendExtraL p := not_obeys (f := sendExtra) (fun _ _ _ _ => sendExtra_iff) [] _ _ s0 d
/-- A header that was sent before is sent once more. -/
theorem sendExtra_wrong1 : ¬SendExtraL (fun a => faked (isAttr "_default_response_headers") (.ok (V.list [])) (sendExtra a)) := sendExtra_wrong [two' "Server"] [two' "server" "x"] (by decide +kernel)
/-- The names that were sent are not put in small letters. -/
theorem sendExtra_wrong2 : ¬SendExtraL (fun a => do if (← readP a.2 "extra_response_headers") ≠ .none then do let d ← iterM (← readP a.2 "_default_response_headers"); extras a.1 a.2 (d.map fun p => (p.members.getD []).headD .none) (← iterM (← readP a.2 "extra_response_headers")) else return .none) := sendExtra_wrong [two' "Server"] [two' "server" "x"] (by decide +kernel)
theorem sendExtra_wrong3 : ¬SendExtraL (fun a => noKw "send_header" (sendExtra a)) := sendExtra_wrong [] [two' "a"] (by decide +kernel)
/-- One header of each name -/
theorem sendExtra_wrong4 : ¬SendExtraL (fun a => faked (isAttr "extra_response_headers") (.ok (V.list [two' "a"])) (sendExtra a)) := sendExtra_wrong [] [two' "a", two' "a"] (by decide +kernel)
theorem sendExtra_wrong5 : ¬SendExtraL (fun a => passes "AttributeError" (sendExtra a)) := sendExtra_wrong [] [V.list [.int 5, st "v"]] (by decide +kernel)
/-- The names are compared by `is` and by type: 1.0 is another name than 1. -/
theorem sendExtra_wrong6 : ¬SendExtraL (fun a => do if (← readP a.2 "extra_response_headers") ≠ .none then do let d ← lowSet a.1 (← iterM (← readP a.2 "_default_response_headers")); extras a.1 a.2 (d.map fun x => if (fltOf x).isSome = true then .none else x) (← iterM (← readP a.2 "extra_response_headers")) else return .none) :=
  not_obeys (f := sendExtra) (fun _ _ _ _ => sendExtra_iff) [] (k0, me1) (slW [("_default_response_headers", .ok (V.list [V.list [.obj 5, st "v"]])), ("extra_response_headers", .ok (V.list [V.list [.obj 6, st "v"]]))] [("lower", [.ok (fltV (Binary64.F64.ofInt 1)), .ok (.int 1)])]) s0 (by decide +kernel)

/-! ### translate_path, guess_type -/
def TranslatePathL (p : V × V → M V) : Prop := Obeys TranslatePathAt p
def tpW (norm : String) (u : A := .ok (st "/a")) : World := slW [("directory", .ok (st "/d"))] [("urllib.parse.unquote", [u, .ok (st "/a")]), ("posixpath.normpath", [.ok (st norm)]), ("os.path.join", [.ok (st "/d/a")])]
theorem translatePath_wrong {p : V × V → M V} (a : String) (w) (d : look [] (p (me1, st a) w s0) ≠ look [] (translatePath (me1, st a) w s0)) : ¬TranslatePathL p := not_obeys (f := translatePath) (fun _ _ _ _ => translatePath_iff) [] _ w s0 d
/-- The words '.' and '..' are joined like any other. -/
theorem translatePath_wrong1 : ¬TranslatePathL (fun a => do
    let p ← plainPath a.2; let e ← slashEnd p; let n ← text (← call "posixpath.normpath" [p])
    let r ← ((splitC 47 n).filter (· ≠ [])).foldlM (fun p t => do let d ← call "os.path.dirname" [.str t]; if (← truthM d) = true then return p else call "os.path.join" [p, .str t]) (← readP a.1 "directory")
    if (← truthM e) = true then slashed r else return r) := translatePath_wrong "/../a" (tpW "../a") (by decide +kernel)
/-- What stands behind ? is not cut. -/
theorem translatePath_wrong2 : ¬TranslatePathL (fun a => reArg "urllib.parse.unquote" (fun _ => [a.2]) (translatePath a)) := translatePath_wrong "/a?b" (tpW "/a") (by decide +kernel)
/-- The slash at the end is lost. -/
theorem translatePath_wrong3 : ¬TranslatePathL (fun a => onAnswer (fun v => if v = st "/d/a/" then st "/d/a" else v) (translatePath a)) := translatePath_wrong "/a/" (tpW "/a" (.ok (st "/a/"))) (by decide +kernel)
theorem translatePath_wrong4 : ¬TranslatePathL (fun a => noKw "urllib.parse.unquote" (translatePath a)) := translatePath_wrong "/a" (tpW "/a") (by decide +kernel)
/-- Bytes that are no UTF-8 are an error. -/
theorem translatePath_wrong5 : ¬TranslatePathL (fun a => do let _ ← call "urllib.parse.unquote" [← headAt 63 (← headAt 35 a.2)] [(cs "errors", st "surrogatepass")]; translatePath a) := translatePath_wrong "/%ff" (tpW "/a" (oops "UnicodeDecodeError" ["ValueError"])) (by decide +kernel)
/-- A word with a directory in it is joined. -/
theorem translatePath_wrong6 : ¬TranslatePathL (fun a => faked (isFn "os.path.dirname") (.ok (st "")) (translatePath a)) := translatePath_wrong "/a" (slW [("directory", .ok (st "/d"))] [("urllib.parse.unquote", [.ok (st "/a")]), ("posixpath.normpath", [.ok (st "/a")]), ("os.path.dirname", [.ok (st "C:")])]) (by decide +kernel)
def GuessTypeL (p : V × V → M V) : Prop := Obeys GuessTypeAt p
def gtW (l : List A) (g : V := .none) (v : A := .ok (st "t")) : World := slW [("extensions_map", o 5), ("default_content_type", .ok (st "x/y"))] [("posixpath.splitext", [.ok (V.list [st "a", st ".GZ"])]), ("in", l), ("[]", [v]), ("mimetypes.guess_file_type", [.ok (V.list [g, .none])])]
theorem guessType_wrong {p : V × V → M V} (w) (d : look [] (p (me1, st "a.GZ") w s0) ≠ look [] (guessType (me1, st "a.GZ") w s0)) : ¬GuessTypeL p := not_obeys (f := guessType) (fun _ _ _ _ => guessType_iff) [] _ w s0 d
/-- The table is asked for small letters only. -/
theorem guessType_wrong1 : ¬GuessTypeL (fun a => reArg "in" (fun l => match l with | [.str t, d] => [.str (lowerT' t), d] | l => l) (guessType a)) := guessType_wrong (gtW [yes]) (by decide +kernel)
theorem guessType_wrong2 : ¬GuessTypeL (fun a => faked (isAttr "default_content_type") (.ok (st "application/octet-stream")) (guessType a)) := guessType_wrong (gtW [no]) (by decide +kernel)
/-- None when no type is known -/
theorem guessType_wrong3 : ¬GuessTypeL (fun a => onAnswer (fun v => if v = st "x/y" then .none else v) (guessType a)) := guessType_wrong (gtW [no]) (by decide +kernel)
theorem guessType_wrong4 : ¬GuessTypeL (fun a => faked (isFn "in") no (guessType a)) := guessType_wrong (gtW [no, yes]) (by decide +kernel)
theorem guessType_wrong5 : ¬GuessTypeL (fun a => passes "KeyError" (guessType a)) := guessType_wrong (gtW [yes] .none (.error KeyE)) (by decide +kernel)

/-! ### list_directory -/
def ListDirectoryL (p : V × V → M V) : Prop := Obeys ListDirectoryAt p
def ldrW (names : A) (dir link : A) : World := slW [("path", .ok (st "/p?q"))] [("os.listdir", [names]), ("urllib.parse.unquote", [.ok (st "/p")]), ("html.escape", [.ok (st "E")]), ("sys.getfilesystemencoding", [.ok (st "utf-8")]), ("os.path.join", [.ok (st "/d/x")]),
  ("os.path.isdir", [dir]), ("os.path.islink", [link]), ("urllib.parse.quote", [.ok (st "Q")]), ("io.BytesIO", [o 5])]
def nms (l : List String) : A := .ok (listV (l.map st))
theorem listDirectory_wrong {p : V × V → M V} (names dir link) (d : look [] (p (me1, st "/d") (ldrW names dir link) s0) ≠ look [] (listDirectory (me1, st "/d") (ldrW names dir link) s0)) : ¬ListDirectoryL p := not_obeys (f := listDirectory) (fun _ _ _ _ => listDirectory_iff) [] _ _ s0 d
/-- The names in the order of os.listdir -/
theorem listDirectory_wrong1 : ¬ListDirectoryL (fun a => do
    match ← tryE (call "os.listdir" [a.2]) ["OSError"] with
    | .inl _ => notFound a.1 "No permission to list directory"
    | .inr l => do
      let l ← namesT (← listU l)
      let d ← plainPath (← readP a.1 "path"); let d ← call "html.escape" [d] [(cs "quote", .bool false)]; let enc ← call "sys.getfilesystemencoding"
      let d ← fmtM d; let e ← fmtM enc; let l ← entries a.2 l
      let b ← encodeS enc (linesOf (topOf e (cs "Directory listing for " ++ d) ++ (l ++ [cs "</ul>\n<hr>\n</body>\n</html>\n"])))
      sendList a.1 enc b) := listDirectory_wrong (nms ["b", "A"]) no no (by decide +kernel)
/-- Capital letters first -/
theorem listDirectory_wrong2 : ¬ListDirectoryL (fun a => reArg "os.path.join" (fun l => match l with | [d, n] => if n = st "a" then [d, st "B"] else [d, st "a"] | l => l) (listDirectory a)) := listDirectory_wrong (nms ["B", "a"]) no no (by decide +kernel)
/-- A link has no '@'. -/
theorem listDirectory_wrong3 : ¬ListDirectoryL (fun a => faked (isFn "os.path.islink") no (listDirectory a)) := listDirectory_wrong (nms ["a"]) yes yes (by decide +kernel)
/-- Quotes become &quot; too. -/
theorem listDirectory_wrong4 : ¬ListDirectoryL (fun a => noKw "html.escape" (listDirectory a)) := listDirectory_wrong (nms []) no no (by decide +kernel)
theorem listDirectory_wrong5 : ¬ListDirectoryL (fun a => skip "send_error" (listDirectory a)) := listDirectory_wrong ose no no (by decide +kernel)
theorem listDirectory_wrong6 : ¬ListDirectoryL (fun a => skip "_send_extra_response_headers" (listDirectory a)) := listDirectory_wrong (nms []) no no (by decide +kernel)
/-- The position in the file is its end. -/
theorem listDirectory_wrong7 : ¬ListDirectoryL (fun a => skip "seek" (listDirectory a)) := listDirectory_wrong (nms []) no no (by decide +kernel)
/-- `except Exception` -/
theorem listDirectory_wrong8 : ¬ListDirectoryL (fun a => tryX (listDirectory a) ["ValueError"] fun _ => notFound a.1 "No permission to list directory") := listDirectory_wrong (oops "ValueError") no no (by decide +kernel)

/-! ### send_head -/
def SendHeadL (p : V → M V) : Prop := Obeys SendHeadAt p
/-- path: what translate_path gives; url: the path of the request; dir and file: whether there is one; ins: what `in` gives, first for the header If-Modified-Since -/
def shdW (path url : String) (dir : A) (file : List A) (ins : List A := [no]) (stat : A := o 6) (opened : A := o 5) : World :=
  slW [("path", .ok (st url)), ("index_pages", .ok (V.list [st "i", st "j"])), ("headers", o 7), ("tzinfo", .ok .none), ("st_mtime", .ok (.int 5))]
    [("translate_path", [.ok (st path)]), ("os.path.isdir", [dir]), ("os.path.isfile", file), ("os.path.join", [.ok (st "/d/i"), .ok (st "/d/j")]), ("urllib.parse.urlsplit", [o 8]), ("urllib.parse.urlunsplit", [.ok (st "U")]), ("[]", [.ok (st "/x")]), ("open", [opened]), ("os.fstat", [stat]), ("in", ins),
     ("email.utils.parsedate_to_datetime", [o 3]), ("replace", [.ok utc]), ("guess_type", [.ok (st "t")]), ("list_directory", [o 9])]
def fileW : World := shdW "/d/a" "/a" no []
theorem sendHead_wrong {p : V → M V} (w) (d : look [] (p me1 w s0) ≠ look [] (sendHead me1 w s0)) : ¬SendHeadL p := not_obeys (f := sendHead) (fun _ _ _ _ => sendHead_iff) [] _ w s0 d
theorem sendHead_wrong1 : ¬SendHeadL (fun o => skip "_send_extra_response_headers" (sendHead o)) := sendHead_wrong fileW (by decide +kernel)
/-- The file is opened as a text. -/
theorem sendHead_wrong2 : ¬SendHeadL (fun o => reArg "open" (fun l => l.take 1) (sendHead o)) := sendHead_wrong fileW (by decide +kernel)
/-- The file is not closed when something raises. -/
theorem sendHead_wrong3 : ¬SendHeadL (fun o => skip "close" (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [no] ose) (by decide +kernel)
/-- A path of a file with a slash behind it gives the file. -/
theorem sendHead_wrong4 : ¬SendHeadL (fun o => do let t ← readP o "translate_path"; if (← callV t [← readP o "path"]) = st "/d/a/" then headers200 o (.obj 5) (st "t") else sendHead o) := sendHead_wrong (shdW "/d/a/" "/a/" no []) (by decide +kernel)
theorem sendHead_wrong5 : ¬SendHeadL (fun o => skip "send_error" (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [no] ok ose) (by decide +kernel)
/-- If-None-Match does not take precedence. -/
theorem sendHead_wrong6 : ¬SendHeadL (fun o => faked (fun c => isFn "in" c && decide (c.args.take 1 = [st "If-None-Match"])) no (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [yes, yes]) (by decide +kernel)
/-- The header If-Modified-Since is not looked at. -/
theorem sendHead_wrong7 : ¬SendHeadL (fun o => faked (isFn "in") no (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [yes, no]) (by decide +kernel)
/-- The parts of a second of the time of the file count. -/
theorem sendHead_wrong8 : ¬SendHeadL (fun o => noKw "replace" (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [yes, no]) (by decide +kernel)
/-- 302 -/
theorem sendHead_wrong9 : ¬SendHeadL (fun o => giving "send_response" (fun l => if l = [cls "HTTPStatus.MOVED_PERMANENTLY"] then [cls "HTTPStatus.FOUND"] else l) (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" yes []) (by decide +kernel)
/-- Only the first index page is looked for. -/
theorem sendHead_wrong10 : ¬SendHeadL (fun o => faked (isAttr "index_pages") (.ok (V.list [st "i"])) (sendHead o)) := sendHead_wrong (shdW "/d/a/" "/a/" yes [no, yes]) (by decide +kernel)
/-- The redirection loses its slash. -/
theorem sendHead_wrong11 : ¬SendHeadL (fun o => reArg "urllib.parse.urlunsplit" (fun _ => [V.list (List.replicate 5 (st "/x"))]) (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" yes []) (by decide +kernel)
/-- A text has no member 6, whatever its length is. -/
theorem sendHead_wrong12 : ¬SendHeadL (fun o => retold (fun _ => cs "string indices must be integers, not 'str'") (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [no] (.ok (st "ab"))) (by decide +kernel)
/-- `fs[5]` -/
theorem sendHead_wrong13 : ¬SendHeadL (fun o => giving "send_header" (fun l => if l = [st "Content-Length", st "g"] then [st "Content-Length", st "f"] else l) (sendHead o)) := sendHead_wrong (shdW "/d/a" "/a" no [] [no] (.ok (st "abcdefgh"))) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
