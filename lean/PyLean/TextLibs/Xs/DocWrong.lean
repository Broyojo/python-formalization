import PyLean.TextLibs.Xs.ServersWrong

/-! The laws of the documenting classes of Lib/xmlrpc/server.py (without markup, docroutine, docserver and generate_html_documentation) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def setTitle (v : V) : M V := putA "self.server_title" v
def setName (v : V) : M V := putA "self.server_name" v
def setDocs (v : V) : M V := putA "self.server_documentation" v
/-- A setter stores its argument, whatever it is, under this one name; nothing is asked, and the answer is None. -/
def SetterLaw (n : String) (p : V → M V) : Prop := ∀ v w s, p v w s = (.ok .none, s.put [(cs n, v)])
/-- Three words, for every state; nothing is asked. -/
def GeneratorInitLaw (p : M V) : Prop := ∀ w s, p w s = (.ok .none, s.put newDocs)
/-- One constant; nothing changes. -/
def GetDataLaw (p : M V) : Prop := ∀ w s, p w s = (.ok (st "42"), s)
/-- The answer is that of the one call `datetime.datetime.now()`, without an argument. -/
def CurrentTimeLaw (p : M V) : Prop := ∀ w s, p w s = w.ask "datetime.datetime.now" [] s
def docs : String := "DocXMLRPCRequestHandler"
def DocHere : Prop := L2 HtmlPageAt htmlPage ∧ GeneratorInitLaw generatorInit ∧ SetterLaw "self.server_title" setTitle ∧ SetterLaw "self.server_name" setName ∧ SetterLaw "self.server_documentation" setDocs ∧ L1 GetCssAt getCss ∧ L0 DoGetAt doGet ∧
  InitLaw "DocXMLRPCRequestHandler" DocServerInitAt (given docs docServerInit) ∧ L0 DocCgiGetAt docCgiGet ∧ L0 DocCgiInitAt docCgiInit ∧ GetDataLaw getData ∧ CurrentTimeLaw currentTime
theorem docHere : DocHere := ⟨fun _ _ _ _ => htmlPage_iff.2 rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => getCss_iff.2 rfl, fun _ _ => doGet_iff.2 rfl, given_law docServerInit_iff, fun _ _ => docCgiGet_iff.2 rfl, fun _ _ => docCgiInit_iff.2 rfl,
  fun _ _ => rfl, fun _ _ => rfl⟩

theorem eq_wrong {p m : M V} (ns : List String) (w s) (d : look ns (p w s) ≠ look ns (m w s)) : p w s ≠ m w s := fun h => d (by rw [h])
def e0 : S := have_ []
theorem page_wrong {p : V → V → M V} (d : look [] (p (st "a&b") (st "<c>") (tell []) e0) ≠ look [] (htmlPage (st "a&b") (st "<c>") (tell []) e0)) : ¬L2 HtmlPageAt p := no2 htmlPage_iff _ _ [] _ _ d
theorem page_wrong1 : ¬L2 HtmlPageAt (fun t c => htmlPage c t) := page_wrong (by decide +kernel)
/-- The title is escaped here. -/
theorem page_wrong2 : ¬L2 HtmlPageAt (fun t c => do htmlPage (← escape t) c) := page_wrong (by decide +kernel)
theorem page_wrong3 : ¬L2 HtmlPageAt (fun t c => do match textOf (← htmlPage t c) with | some r => return .str (r ++ [10]) | none => raise badShape) := page_wrong (by decide +kernel)
theorem gen_wrong {p : M V} (d : look iN (p (tell []) e0) ≠ look iN (generatorInit (tell []) e0)) : ¬GeneratorInitLaw p := fun L => eq_wrong iN _ _ d (L _ _)
theorem generatorInit_wrong1 : ¬GeneratorInitLaw (do puts (docWords.take 2); return .none) := gen_wrong (by decide +kernel)
theorem generatorInit_wrong2 : ¬GeneratorInitLaw (do puts docWords; putA "self.server_name" (st "XML-RPC Server")) := gen_wrong (by decide +kernel)
/-- A title that is there stays. -/
theorem generatorInit_wrong3 : ¬GeneratorInitLaw (fun w s => match s.attrs (cs "self.server_title") with | some v => (.ok .none, s.put (docWords.take 2 ++ [(cs "self.server_title", v)])) | none => generatorInit w s) :=
  fun L => absurd (congrArg (look iN) (L (tell []) (have_ [("self.server_title", st "x")]))) (by decide +kernel)
theorem set_wrong {n} {p : V → M V} (v : V) (d : look iN (p v (tell []) e0) ≠ look iN (.ok .none, e0.put [(cs n, v)])) : ¬SetterLaw n p := fun L => d (congrArg (look iN) (L v (tell []) e0))
theorem setTitle_wrong1 : ¬SetterLaw "self.server_title" setName := set_wrong (st "x") (by decide +kernel)
theorem setTitle_wrong2 : ¬SetterLaw "self.server_title" (fun v => do let _ ← setTitle v; return v) := set_wrong (st "x") (by decide +kernel)
theorem setTitle_wrong3 : ¬SetterLaw "self.server_title" (fun v => do setTitle (.str (← strM v))) := set_wrong .none (by decide +kernel)
theorem setName_wrong1 : ¬SetterLaw "self.server_name" setTitle := set_wrong (st "x") (by decide +kernel)
theorem setName_wrong2 : ¬SetterLaw "self.server_name" (fun v => do let _ ← setTitle v; setName v) := set_wrong (st "x") (by decide +kernel)
theorem setName_wrong3 : ¬SetterLaw "self.server_name" (fun v => do ifV v (setName v) (return .none)) := set_wrong (st "") (by decide +kernel)
theorem setDocs_wrong1 : ¬SetterLaw "self.server_documentation" setName := set_wrong (st "x") (by decide +kernel)
theorem setDocs_wrong2 : ¬SetterLaw "self.server_documentation" (fun v => do ifV v (setDocs v) (setDocs (st "")))  := set_wrong .none (by decide +kernel)
theorem setDocs_wrong3 : ¬SetterLaw "self.server_documentation" (fun _ => return .none) := set_wrong (st "x") (by decide +kernel)

/-! ### _get_css and do_GET -/
def file (r : List A) : List A := [okS "/x/server.py", okS "/x", okS "/x/../p", ok (.obj 1), ok (.obj 2)] ++ r
theorem css_wrong {p : V → M V} (l) (d : look [] (p (st "/a.css") (tell l) e0) ≠ look [] (getCss (st "/a.css") (tell l) e0)) : ¬L1 GetCssAt p := no1 getCss_iff _ [] _ _ d
/-- The file is opened as a text. -/
theorem getCss_wrong1 : ¬L1 GetCssAt (fun u => relog "open" (fun c => { c with kw := [] }) (getCss u)) := css_wrong (file [ok (bytesV (cs "c"))]) (by decide +kernel)
/-- The file stays open when the reading raises. -/
theorem getCss_wrong2 : ¬L1 GetCssAt (fun u w s => match getCss u w s with | (.error e, s) => (.error e, { s with log := s.log.filter fun c => !(c.fn == cs "__exit__") }) | r => r) := css_wrong (file [boom]) (by decide +kernel)
/-- The url is the name of the file. -/
theorem getCss_wrong3 : ¬L1 GetCssAt (fun u => relog "os.path.join" (fun c => { c with args := c.args.take 3 ++ [u] }) (getCss u)) := css_wrong (file [ok (bytesV (cs "c"))]) (by decide +kernel)
/-- An exception that __exit__ keeps goes on. -/
theorem getCss_wrong4 : ¬L1 GetCssAt (fun u => do let r ← getCss u; if r = .none then raise (valueX "x") else return r) := css_wrong (file [boom, ok (.bool true)]) (by decide +kernel)
def at_ (p : String) : S := have_ [("self.path", st p), ("self.server", .obj 3), ("self.wfile", .obj 4)]
theorem do_wrong {p : M V} (path : String) (l) (d : look [] (p (tell l) (at_ path)) ≠ look [] (doGet (tell l) (at_ path))) : ¬L0 DoGetAt p := no0 doGet_iff [] _ _ d
def cssA : List A := [ok (.bool true), ok (bytesV (cs "abc"))]
def pageA : List A := [ok (.bool true), okS "<p>", ok (bytesV (cs "<p>"))]
/-- A path that is not right is answered too. -/
theorem doGet_wrong1 : ¬L0 DoGetAt (do let _ ← call "self.is_rpc_path_valid"; sendPage "text/html" (← encodeV (← method "generate_html_documentation" (← dh "self.server") []) [st "utf-8"])) := do_wrong "/x" [ok (.bool false)] (by decide +kernel)
/-- The style sheet has the type of a page. -/
theorem doGet_wrong2 : ¬L0 DoGetAt (relog "self.send_header" (fun c => if c.args = [st "Content-Type", st "text/css; charset=UTF-8"] then { c with args := [st "Content-Type", st "text/html; charset=UTF-8"] } else c) doGet) := do_wrong "/a.css" cssA (by decide +kernel)
/-- '.css' anywhere in the path -/
theorem doGet_wrong3 : ¬L0 DoGetAt (do ifV (← call "self.is_rpc_path_valid") (do sendPage "text/css" (← call "self._get_css" [← dh "self.path"])) (return .none)) := do_wrong "/a.css/" pageA (by decide +kernel)
/-- An error of making the page gets the status 500. -/
theorem doGet_wrong4 : ¬L0 DoGetAt (tryX doGet ["Exception"] fun _ => call "self.send_response" [.int 500]) := do_wrong "/" [ok (.bool true), boom] (by decide +kernel)

/-! ### The servers with documentation, and ExampleService -/
theorem docServerInit_wrong1 : ¬InitLaw docs DocServerInitAt (given docs serverInit) := init_wrong docServerInit_iff none none none (by decide +kernel)
theorem docServerInit_wrong2 : ¬InitLaw docs DocServerInitAt (given simple docServerInit) := init_wrong docServerInit_iff none none none (by decide +kernel)
theorem docServerInit_wrong3 : ¬InitLaw docs DocServerInitAt (fun x h l a _ => given docs docServerInit x h l a none) := init_wrong docServerInit_iff none utf none (by decide +kernel)
theorem docGet_wrong {p : M V} (d : look [] (p (tell [okS "é", ok (bytesV [195, 169])]) ioS) ≠ look [] (docCgiGet (tell [okS "é", ok (bytesV [195, 169])]) ioS)) : ¬L0 DocCgiGetAt p := no0 docCgiGet_iff [] _ _ d
/-- The length is that of the text. -/
theorem docCgiGet_wrong1 : ¬L0 DocCgiGetAt (relog "print" (fun c => if c.args = [st "Content-Length: 2"] then { c with args := [st "Content-Length: 1"] } else c) docCgiGet) := docGet_wrong (by decide +kernel)
theorem docCgiGet_wrong2 : ¬L0 DocCgiGetAt handleGet := docGet_wrong (by decide +kernel)
theorem docCgiGet_wrong3 : ¬L0 DocCgiGetAt (relog "print" (fun c => if c.args = [st "Content-Type: text/html"] then { c with args := [st "Content-Type: text/xml"] } else c) docCgiGet) := docGet_wrong (by decide +kernel)
theorem docInit_wrong {p : M V} (d : look iN (p (tell []) e0) ≠ look iN (docCgiInit (tell []) e0)) : ¬L0 DocCgiInitAt p := no0 docCgiInit_iff iN _ _ d
theorem docCgiInit_wrong1 : ¬L0 DocCgiInitAt generatorInit := docInit_wrong (by decide +kernel)
theorem docCgiInit_wrong2 : ¬L0 DocCgiInitAt (dispInit (.bool false) .none (.bool false)) := docInit_wrong (by decide +kernel)
theorem docCgiInit_wrong3 : ¬L0 DocCgiInitAt (do let _ ← docCgiInit; putA "self.allow_none" (.bool true)) := docInit_wrong (by decide +kernel)
theorem getData_wrong {p : M V} (d : look iN (p (tell []) e0) ≠ look iN (getData (tell []) e0)) : ¬GetDataLaw p := fun L => eq_wrong iN _ _ d (L _ _)
theorem getData_wrong1 : ¬GetDataLaw (return .int 42) := getData_wrong (by decide +kernel)
theorem getData_wrong2 : ¬GetDataLaw (do let _ ← putA "self.funcs" .none; getData) := getData_wrong (by decide +kernel)
theorem getData_wrong3 : ¬GetDataLaw (do let _ ← call "print"; getData) := getData_wrong (by decide +kernel)
theorem time_wrong {p : M V} (l) (d : look [] (p (tell l) e0) ≠ look [] (currentTime (tell l) e0)) : ¬CurrentTimeLaw p := fun L => eq_wrong (m := currentTime) [] _ _ d (L _ _)
theorem currentTime_wrong1 : ¬CurrentTimeLaw (call "datetime.datetime.now" [.none]) := time_wrong [] (by decide +kernel)
theorem currentTime_wrong2 : ¬CurrentTimeLaw (do return .str (← strM (← currentTime))) := time_wrong [ok (.obj 1), okS "t"] (by decide +kernel)
theorem currentTime_wrong3 : ¬CurrentTimeLaw (tryX currentTime ["OSError"] fun _ => return .none) := time_wrong [.error oserr] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
