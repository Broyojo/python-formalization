import PyLean.TextLibs.Sx.GenWrong
import PyLean.TextLibs.Sx.Expat

/-! The laws of Sx/Expat.lean (Lib/xml/sax/expatreader.py and __init__.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws -/
/-- ExpatLocator: __init__, getColumnNumber, getLineNumber, getPublicId, getSystemId -/
def LocatorHere : Prop := L1 LocInitAt locInit ∧ L0 LocColumnAt locColumn ∧ L0 LocLineAt locLine ∧ L0 (LocIdAt "getPublicId") (locId "getPublicId") ∧ L0 (LocIdAt "getSystemId") (locId "getSystemId")
theorem locatorHere : LocatorHere := ⟨fun _ _ _ => locInit_iff.2 rfl, fun _ _ => locColumn_iff.2 rfl, fun _ _ => locLine_iff.2 rfl, fun _ _ => locId_iff.2 rfl, fun _ _ => locId_iff.2 rfl⟩
/-- ExpatParser(namespaceHandling=0, bufsize=2**16-20) -/
def ExpatInitLaw (p : O → O → M V) : Prop := ∀ a b a' b', Arg a (V.int 0) a' → Arg b (V.int 65516) b' → L0 (ExpatInitAt a' b') (p a b)
def expatInitA (a b : O) : M V := expatInit (dflt a (.int 0)) (dflt b (.int 65516))
/-- feed(data, isFinal=False) -/
def FeedLaw (p : V → O → M V) : Prop := ∀ d f f', Arg f (V.bool false) f' → L0 (FeedAt d f') (p d f)
def feedA (d : V) (f : O) : M V := feed d (dflt f (.bool false))
/-- In the order of the file: __init__, parse, prepareParser, setContentHandler, getFeature, setFeature, getProperty, setProperty, feed, flush, _close_source, close, _reset_cont_handler, _reset_lex_handler_prop, reset, getColumnNumber, getLineNumber, getPublicId, getSystemId -/
def ExpatHere : Prop := ExpatInitLaw expatInitA ∧ Each1 ExpatParseAt expatParse ∧ L1 PrepParserAt prepParser ∧ L1 SetContAt setCont ∧ L1 GetFeatureAt getFeature ∧ L2 SetFeatureAt setFeature ∧ L1 GetPropertyAt getProperty ∧ L2 SetPropertyAt setProperty ∧
  FeedLaw feedA ∧ L0 FlushAt flush ∧ L0 CloseSourceAt closeSource ∧ L0 CloseAt close ∧ L0 ResetContAt resetCont ∧ L0 ResetLexAt resetLex ∧ L0 ResetAt reset ∧ L0 ColumnAt column ∧ L0 LineAt line ∧
  Gives "ExpatParser" "_source" "getPublicId" 0 (give "ExpatParser" "_source" "getPublicId") ∧ Gives "ExpatParser" "_source" "getSystemId" 0 (give "ExpatParser" "_source" "getSystemId")
theorem expatHere : ExpatHere := ⟨fun _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact expatInit_iff.2 rfl, ⟨fun _ _ _ _ => expatParse_iff.2 rfl, expatParse_settled⟩, fun _ _ _ => prepParser_iff.2 rfl, fun _ _ _ => setCont_iff.2 rfl, fun _ _ _ => getFeature_iff.2 rfl,
  fun _ _ _ _ => setFeature_iff.2 rfl, fun _ _ _ => getProperty_iff.2 rfl, fun _ _ _ _ => setProperty_iff.2 rfl, fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact feed_iff.2 rfl, fun _ _ => flush_iff.2 rfl, fun _ _ => closeSource_iff.2 rfl, fun _ _ => close_iff.2 rfl,
  fun _ _ => resetCont_iff.2 rfl, fun _ _ => resetLex_iff.2 rfl, fun _ _ => reset_iff.2 rfl, fun _ _ => column_iff.2 rfl, fun _ _ => line_iff.2 rfl, gives, gives⟩
def StartNSLaw' (p : Nat → V → V → M V) : Prop := ∀ k a, Loops (fun n => StartElNSAt n k a) fun n => p n k a
/-- start_doctype_decl(name, sysid, pubid, has_internal_subset): the public id comes before the system id, and the last argument is dropped. -/
def DoctypeLaw (p : V → V → V → V → M V) : Prop := ∀ name sysid pubid internal, L0 (PassAt "ExpatParser" "_lex_handler_prop" "startDTD" [name, pubid, sysid]) (p name sysid pubid internal)
/-- unparsed_entity_decl(name, base, sysid, pubid, notation_name) and notation_decl(name, base, sysid, pubid): base is dropped. -/
def UnparsedLaw (p : V → V → V → V → V → M V) : Prop := ∀ name base sysid pubid n, L0 (PassAt "ExpatParser" "_dtd_handler" "unparsedEntityDecl" [name, pubid, sysid, n]) (p name base sysid pubid n)
def NotationLaw (p : V → V → V → V → M V) : Prop := ∀ name base sysid pubid, L0 (PassAt "ExpatParser" "_dtd_handler" "notationDecl" [name, pubid, sysid]) (p name base sysid pubid)
def EntityLaw (p : Nat → V → V → V → V → M V) : Prop := ∀ c b i q, Loops (fun n => EntityRefAt n c b i q) fun n => p n c b i q
/-- create_parser(*args, **kwargs) -/
def CreateLaw (p : List V → List (T × V) → M V) : Prop := ∀ l kw w s, p l kw w s = w.ask "ExpatParser" l s kw
def createParser (l : List V) (kw : List (T × V)) : M V := call "ExpatParser" l kw
/-- In the order of the file: start_element, end_element, start_element_ns, end_element_ns, processing_instruction, character_data, start_namespace_decl, end_namespace_decl, start_doctype_decl, unparsed_entity_decl, notation_decl, external_entity_ref, skipped_entity_handler, create_parser, __getattr__ of the module -/
def HandlersHere : Prop := L2 StartElAt startEl ∧ Passes "ExpatParser" "_cont_handler" "endElement" 1 (pass "ExpatParser" "_cont_handler" "endElement") ∧ StartNSLaw' startElNS ∧ L1 EndElNSAt endElNS ∧
  Passes "ExpatParser" "_cont_handler" "processingInstruction" 2 (pass "ExpatParser" "_cont_handler" "processingInstruction") ∧ Passes "ExpatParser" "_cont_handler" "characters" 1 (pass "ExpatParser" "_cont_handler" "characters") ∧
  Passes "ExpatParser" "_cont_handler" "startPrefixMapping" 2 (pass "ExpatParser" "_cont_handler" "startPrefixMapping") ∧ Passes "ExpatParser" "_cont_handler" "endPrefixMapping" 1 (pass "ExpatParser" "_cont_handler" "endPrefixMapping") ∧
  DoctypeLaw startDoctype ∧ UnparsedLaw unparsedDecl ∧ NotationLaw notationDecl ∧ EntityLaw entityRef ∧ L2 SkippedAt skipped ∧ CreateLaw createParser ∧ L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") (moduleAttr "xml.sax.expatreader" "0.20")
theorem handlersHere : HandlersHere := ⟨fun _ _ _ _ => startEl_iff.2 rfl, passes, fun k a => ⟨fun _ _ _ => startElNS_iff.2 rfl, startElNS_settled k a⟩, fun _ _ _ => endElNS_iff.2 rfl, passes, passes, passes, passes, fun _ _ _ _ _ _ => pass_iff.2 rfl, fun _ _ _ _ _ _ _ => pass_iff.2 rfl, fun _ _ _ _ _ _ => pass_iff.2 rfl,
  fun c b i q => ⟨fun _ _ _ => entityRef_iff.2 rfl, entityRef_settled c b i q⟩, fun _ _ _ _ => skipped_iff.2 rfl, fun _ _ _ _ => rfl, fun _ _ _ => moduleAttr_iff.2 rfl⟩
/-- parse(source, handler, errorHandler=ErrorHandler()) and parseString: the default is one object, which was made with the function; each of the two has its own. -/
def ParseLaw (At : V → V → V → World → S → R V → Prop) (p : V → V → O → M V) : Prop := ∀ v h e e', Arg e (cls "the default ErrorHandler") e' → L0 (At v h e') (p v h e)
def parseA (v h : V) (e : O) : M V := parseIt v h (dflt e (cls "the default ErrorHandler"))
def stringA (v h : V) (e : O) : M V := parseString v h (dflt e (cls "the default ErrorHandler"))
/-- make_parser(parser_list=()) -/
def MakeLaw (p : O → M V) : Prop := ∀ l l', Arg l (Dt.tupleV []) l' → L0 (MakeParserAt l') (p l)
def makeA (l : O) : M V := makeParser (dflt l (Dt.tupleV []))
/-- In the order of the file: parse, parseString, make_parser, _create_parser -/
def SaxHere : Prop := ParseLaw ParseItAt parseA ∧ ParseLaw ParseStringAt stringA ∧ MakeLaw makeA ∧ L1 CreateItAt createIt
theorem saxHere : SaxHere := ⟨fun _ _ _ _ a _ _ => by rw [arg_iff.1 a]; exact parseIt_iff.2 rfl, fun _ _ _ _ a _ _ => by rw [arg_iff.1 a]; exact parseString_iff.2 rfl, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact makeParser_iff.2 rfl, fun _ _ _ => createIt_iff.2 rfl⟩

/-! ### ExpatLocator -/
def refS : S := have_ [("self._ref", .obj 1)]
theorem lin_wrong {p : V → M V} (l) (h : look ["self._ref"] (p (.obj 7) (tell l) e0) ≠ look ["self._ref"] (locInit (.obj 7) (tell l) e0)) : ¬L1 LocInitAt p := no1 locInit_iff (.obj 7) ["self._ref"] _ _ h
/-- The parser itself is kept, which makes a cycle. -/
theorem lin_wrong1 : ¬L1 LocInitAt (setsA "self._ref") := lin_wrong [ob 1] (by decide +kernel)
/-- An object without weak references is kept itself. -/
theorem lin_wrong2 : ¬L1 LocInitAt (fun v => tryX (locInit v) ["TypeError"] fun _ => setsA "self._ref" v) := lin_wrong [.error (typeX (cs "cannot create weak reference"))] (by decide +kernel)
/-- The proxy is given back and not kept. -/
theorem lin_wrong3 : ¬L1 LocInitAt (fun v => call "_mkproxy" [v]) := lin_wrong [ob 1] (by decide +kernel)
theorem lco_wrong {p : M V} (l) (h : look [] (p (tell l) refS) ≠ look [] (locColumn (tell l) refS)) : ¬L0 LocColumnAt p := no0 locColumn_iff [] _ _ h
/-- 0 without a parser, and the line for the column, and an attribute of the locator that is gone -/
theorem lco_wrong1 : ¬L0 LocColumnAt (do let r ← locColumn; if r = .none then return .int 0 else return r) := lco_wrong [okN] (by decide +kernel)
theorem lco_wrong2 : ¬L0 LocColumnAt (locPlace .none lineOf) := lco_wrong [ob 2, ob 2, .ok (.int 3)] (by decide +kernel)
theorem lco_wrong3 : ¬L0 LocColumnAt (tryX locColumn ["ReferenceError"] fun _ => return .none) := lco_wrong [.error (builtinX "ReferenceError" [] (cs "weakly-referenced object no longer exists"))] (by decide +kernel)
theorem lli_wrong {p : M V} (l) (h : look [] (p (tell l) refS) ≠ look [] (locLine (tell l) refS)) : ¬L0 LocLineAt p := no0 locLine_iff [] _ _ h
/-- None without a parser, as for the column; the column for the line; and 0 in the place of 1 -/
theorem lli_wrong1 : ¬L0 LocLineAt (locPlace .none lineOf) := lli_wrong [okN] (by decide +kernel)
theorem lli_wrong2 : ¬L0 LocLineAt (locPlace (.int 1) columnOf) := lli_wrong [ob 2, ob 2, .ok (.int 3)] (by decide +kernel)
theorem lli_wrong3 : ¬L0 LocLineAt (locPlace (.int 0) lineOf) := lli_wrong [okN] (by decide +kernel)
theorem lid_wrong {m : String} {p : M V} (l s) (h : look [] (p (tell l) s) ≠ look [] (locId m (tell l) s)) : ¬L0 (LocIdAt m) p := no0 locId_iff [] _ _ h
/-- For both ids: the other id; an error in the place of None when there is no reader; the answer dropped; a lookup in the reader and not in its source -/
theorem lid_wrong1 : ¬L0 (LocIdAt "getPublicId") (locId "getSystemId") ∧ ¬L0 (LocIdAt "getSystemId") (locId "getPublicId") := ⟨lid_wrong [ob 2] refS (by decide +kernel), lid_wrong [ob 2] refS (by decide +kernel)⟩
theorem lid_wrong2 : ∀ m ∈ ["getPublicId", "getSystemId"], ¬L0 (LocIdAt m) (do let r ← loc; let v ← method "._source" r []; method m v []) := by
  intro m h; have k : ∀ m ∈ ["getPublicId", "getSystemId"], look [] ((do let r ← loc; let v ← method "._source" r []; method m v [] : M V) (tell []) (have_ [("self._ref", .none)])) ≠ look [] (locId m (tell []) (have_ [("self._ref", .none)])) := by decide +kernel
  exact lid_wrong _ _ (k m h)
theorem lid_wrong3 : ∀ m ∈ ["getPublicId", "getSystemId"], ¬L0 (LocIdAt m) (Sv.quiet (locId m)) := by
  intro m h; have k : ∀ m ∈ ["getPublicId", "getSystemId"], look [] ((Sv.quiet (locId m) : M V) (tell [ob 2, .ok (st "i")]) refS) ≠ look [] (locId m (tell [ob 2, .ok (st "i")]) refS) := by decide +kernel
  exact lid_wrong _ _ (k m h)
theorem lid_wrong4 : ∀ m ∈ ["getPublicId", "getSystemId"], ¬L0 (LocIdAt m) (do let r ← loc; method m r []) := by
  intro m h; have k : ∀ m ∈ ["getPublicId", "getSystemId"], look [] ((do let r ← loc; method m r [] : M V) (tell [ob 2, .ok (st "i")]) refS) ≠ look [] (locId m (tell [ob 2, .ok (st "i")]) refS) := by decide +kernel
  exact lid_wrong _ _ (k m h)

/-! ### ExpatParser -/
def attrsP : List String := ["_source", "_parser", "_namespaces", "_lex_handler_prop", "_parsing", "_entity_stack", "_external_ges", "_interning", "_cont_handler", "_err_handler", "_bufsize", "_decl_handler_prop"].map ("self." ++ ·) ++ ["object 0", "object 1", "the next object"]
/-- The reader with the parser 1, the source 2, a content handler 3, a lexical handler 4, an error handler 5, an entity resolver 6; l comes before these. -/
def exS (l : List (String × V) := []) (stack : List V := []) : S := have_ (l.map (fun x => ("self." ++ x.1, x.2)) ++ [("self._parser", .obj 1), ("self._source", .obj 2), ("self._cont_handler", .obj 3), ("self._lex_handler_prop", .obj 4), ("self._err_handler", .obj 5), ("self._ent_handler", .obj 6),
  ("self._namespaces", .int 0), ("self._parsing", .bool false), ("self._external_ges", .int 0), ("self._interning", .none), ("self._bufsize", .int 9), ("self._entity_stack", refV 0), ("object 0", V.list stack), ("the next object", .int 1)])
theorem ini_wrong' {p : O → O → M V} (a b) (h : look attrsP (p a b (tell [ob 1, ob 2, ob 3, ob 4, ob 5]) (exS [] [.none])) ≠ look attrsP (expatInitA a b (tell [ob 1, ob 2, ob 3, ob 4, ob 5]) (exS [] [.none]))) : ¬ExpatInitLaw p :=
  fun L => no0 (At := ExpatInitAt (dflt a (.int 0)) (dflt b (.int 65516))) (m := expatInitA a b) expatInit_iff attrsP _ _ h (L a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl))
/-- The size of a buffer is 2**16, as for an IncrementalParser. -/
theorem exi_wrong1 : ¬ExpatInitLaw (fun a b => expatInitA a (some (dflt b (.int 65536)))) := ini_wrong' none none (by decide +kernel)
/-- External entities are read. -/
theorem exi_wrong2 : ¬ExpatInitLaw (fun a b => do let r ← expatInitA a b; set "self._external_ges" (.int 1); return r) := ini_wrong' none none (by decide +kernel)
/-- The stack that is there is emptied, where a new one is made. -/
theorem exi_wrong3 : ¬ExpatInitLaw (fun a b => do let r ← expatInitA a b; let _ ← writeTo (refV 0) .nil; set "self._entity_stack" (refV 0); return r) := ini_wrong' none none (by decide +kernel)
/-- The namespaces are dropped. -/
theorem exi_wrong4 : ¬ExpatInitLaw (fun _ b => expatInitA none b) := ini_wrong' (some (.int 1)) none (by decide +kernel)
theorem par_wrong' {p : Nat → V → M V} (l) (h : look attrsP (p 5 (st "f") (tell l) (exS)) ≠ look attrsP (expatParse 5 (st "f") (tell l) (exS))) : ¬Each1 ExpatParseAt p := fun L => no0 (At := ExpatParseAt 5 (st "f")) (m := expatParse 5 (st "f")) expatParse_iff attrsP _ _ h (L.1 5 (st "f"))
/-- An error leaves the source open. -/
theorem exp_wrong1 : ¬Each1 ExpatParseAt (fun n v => without "self._close_source" (expatParse n v)) := par_wrong' [ob 7, boom] (by decide +kernel)
/-- The source is closed only for an Exception, and not for a KeyboardInterrupt. -/
theorem exp_wrong2 : ¬Each1 ExpatParseAt (fun n v w s => match expatParse n v w s with | (.error e, t) => (.error e, if e.mro.contains (cs "Exception") then t else { t with log := t.log.dropLast }) | r => r) :=
  par_wrong' [ob 7, .error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩] (by decide +kernel)
/-- The error is passed over. -/
theorem exp_wrong3 : ¬Each1 ExpatParseAt (fun n v => tryX (expatParse n v) ["ValueError"] fun _ => return .none) := par_wrong' [ob 7, boom] (by decide +kernel)
/-- The handler hears nothing of the locator. -/
theorem exp_wrong4 : ¬Each1 ExpatParseAt (fun n v => without "ExpatLocator" (expatParse n v)) := par_wrong' [ob 7] (by decide +kernel)
theorem pre_wrong {p : V → M V} (l) (h : look attrsP (p (.obj 7) (tell l) (exS)) ≠ look attrsP (prepParser (.obj 7) (tell l) (exS))) : ¬L1 PrepParserAt p := no1 prepParser_iff (.obj 7) attrsP _ _ h
/-- A base of None is set. -/
theorem pre_wrong1 : ¬L1 PrepParserAt (fun v => do let i ← method "getSystemId" v []; Sv.quiet (onParser "SetBase" [i])) := pre_wrong [okN] (by decide +kernel)
/-- Nothing is set. -/
theorem pre_wrong2 : ¬L1 PrepParserAt (fun v => Sv.quiet (method "getSystemId" v [])) := pre_wrong [.ok (st "i"), ob 8, .ok (st "i")] (by decide +kernel)
/-- The public id is the base. -/
theorem pre_wrong3 : ¬L1 PrepParserAt (fun v => relog "getSystemId" (fun c => { c with fn := cs "getPublicId" }) (prepParser v)) := pre_wrong [.ok (st "i"), ob 8, .ok (st "i")] (by decide +kernel)
theorem sco_wrong {p : V → M V} (b) (h : look attrsP (p (.obj 7) (tell []) (exS [("_parsing", .bool b)])) ≠ look attrsP (setCont (.obj 7) (tell []) (exS [("_parsing", .bool b)]))) : ¬L1 SetContAt p := no1 setCont_iff (.obj 7) attrsP _ _ h
/-- A parser that runs keeps the old handler. -/
theorem sco_wrong1 : ¬L1 SetContAt (setsA "self._cont_handler") := sco_wrong true (by decide +kernel)
/-- The parser is told also when none runs. -/
theorem sco_wrong2 : ¬L1 SetContAt (fun v => do let _ ← setsA "self._cont_handler" v; Sv.quiet (call "self._reset_cont_handler")) := sco_wrong false (by decide +kernel)
/-- The parser is told before the new handler is there. -/
theorem sco_wrong3 : ¬L1 SetContAt (fun v => do let _ ← setCont v; set "self._cont_handler" (.obj 3); return .none) := sco_wrong true (by decide +kernel)
def feat (n : String) : V := st ("http://xml.org/sax/features/" ++ n)
def prop (n : String) : V := st ("http://xml.org/sax/properties/" ++ n)
theorem gfe_wrong {p : V → M V} (n s) (h : look attrsP (p n (tell []) s) ≠ look attrsP (getFeature n (tell []) s)) : ¬L1 GetFeatureAt p := no1 getFeature_iff n attrsP _ _ h
/-- The interning dict is given for its feature. -/
theorem gfe_wrong1 : ¬L1 GetFeatureAt (fun n => whenEq n "http://xml.org/sax/features/string-interning" (ex "_interning") (getFeature n)) := gfe_wrong (feat "string-interning") (exS) (by decide +kernel)
/-- The validation is not known. -/
theorem gfe_wrong2 : ¬L1 GetFeatureAt (fun n => whenEq n "http://xml.org/sax/features/validation" (unknown "Feature" n) (getFeature n)) := gfe_wrong (feat "validation") (exS) (by decide +kernel)
/-- An unknown feature is 0. -/
theorem gfe_wrong3 : ¬L1 GetFeatureAt (fun n => tryX (getFeature n) ["SAXNotRecognizedException"] fun _ => return .int 0) := gfe_wrong (st "x") (exS) (by decide +kernel)
/-- External parameter entities follow the general ones. -/
theorem gfe_wrong4 : ¬L1 GetFeatureAt (fun n => whenEq n "http://xml.org/sax/features/external-parameter-entities" (ex "_external_ges") (getFeature n)) := gfe_wrong (feat "external-parameter-entities") (exS [("_external_ges", .int 1)]) (by decide +kernel)
theorem sfe_wrong {p : V → V → M V} (n v s) (h : look attrsP (p n v (tell []) s) ≠ look attrsP (setFeature n v (tell []) s)) : ¬L2 SetFeatureAt p := no2 setFeature_iff n v attrsP _ _ h
/-- Features may change while a parser runs. -/
theorem sfe_wrong1 : ¬L2 SetFeatureAt (fun n v => seen "self._parsing" (.bool false) (setFeature n v)) := sfe_wrong (feat "namespaces") (.int 1) (exS [("_parsing", .bool true)]) (by decide +kernel)
/-- A true state for the interning always makes a new dict. -/
theorem sfe_wrong2 : ¬L2 SetFeatureAt (fun n v => seen "self._interning" .none (setFeature n v)) := sfe_wrong (feat "string-interning") (.int 1) (exS [("_interning", .obj 8)]) (by decide +kernel)
/-- A false state keeps the dict. -/
theorem sfe_wrong3 : ¬L2 SetFeatureAt (fun n v => whenEq n "http://xml.org/sax/features/string-interning" (ifV v (interning v) (return .none)) (setFeature n v)) := sfe_wrong (feat "string-interning") (.int 0) (exS [("_interning", .obj 8)]) (by decide +kernel)
/-- Validation is taken in silence. -/
theorem sfe_wrong4 : ¬L2 SetFeatureAt (fun n v => tryX (setFeature n v) ["SAXNotSupportedException"] fun _ => return .none) := sfe_wrong (feat "validation") (.int 1) (exS) (by decide +kernel)
/-- Validation is refused also when it is switched off. -/
theorem sfe_wrong5 : ¬L2 SetFeatureAt (fun n v => whenEq n "http://xml.org/sax/features/validation" (raise (notSupported "expat does not support validation")) (setFeature n v)) := sfe_wrong (feat "validation") (.int 0) (exS) (by decide +kernel)
theorem gpr_wrong {p : V → M V} (n l s) (h : look attrsP (p n (tell l) s) ≠ look attrsP (getProperty n (tell l) s)) : ¬L1 GetPropertyAt p := no1 getProperty_iff n attrsP _ _ h
/-- The XML string without a parser is None. -/
theorem gpr_wrong1 : ¬L1 GetPropertyAt (fun n => tryX (getProperty n) ["SAXNotSupportedException"] fun _ => return .none) := gpr_wrong (prop "xml-string") [] (exS [("_parser", .none)]) (by decide +kernel)
/-- Whether there is a GetInputContext is not asked. -/
theorem gpr_wrong2 : ¬L1 GetPropertyAt (fun n => without "hasattr" (getProperty n)) := gpr_wrong (prop "xml-string") [yes_, yes_, .ok (bk "<a>")] (exS) (by decide +kernel)
/-- A parser that is closed counts as none. -/
theorem gpr_wrong3 : ¬L1 GetPropertyAt (fun n => tryX (getProperty n) ["SAXNotRecognizedException"] fun _ => raise (notSupported "XML string cannot be returned when not parsing")) := gpr_wrong (prop "xml-string") [] (exS [("_parser", closedV .none .none)]) (by decide +kernel)
/-- The declaration handler has a value too. -/
theorem gpr_wrong4 : ¬L1 GetPropertyAt (fun n => whenEq n "http://xml.org/sax/properties/declaration-handler" (return .none) (getProperty n)) := gpr_wrong (prop "declaration-handler") [] (exS) (by decide +kernel)
theorem spr_wrong {p : V → V → M V} (n s) (h : look attrsP (p n (.obj 7) (tell []) s) ≠ look attrsP (setProperty n (.obj 7) (tell []) s)) : ¬L2 SetPropertyAt p := no2 setProperty_iff n (.obj 7) attrsP _ _ h
/-- The lexical handler does not go to a parser that runs. -/
theorem spr_wrong1 : ¬L2 SetPropertyAt (fun n v => without "self._reset_lex_handler_prop" (setProperty n v)) := spr_wrong (prop "lexical-handler") (exS [("_parsing", .bool true)]) (by decide +kernel)
/-- The XML string is not recognized. -/
theorem spr_wrong2 : ¬L2 SetPropertyAt (fun n v => tryX (setProperty n v) ["SAXNotSupportedException"] fun _ => unknown "Property" n) := spr_wrong (prop "xml-string") (exS) (by decide +kernel)
/-- An unknown property is passed over. -/
theorem spr_wrong3 : ¬L2 SetPropertyAt (fun n v => tryX (setProperty n v) ["SAXNotRecognizedException"] fun _ => return .none) := spr_wrong (st "x") (exS) (by decide +kernel)
/-- The interning dict is refused while a parser runs. -/
theorem spr_wrong4 : ¬L2 SetPropertyAt (fun n v => do let p ← ex "_parsing"; ifV p (raise (notSupported "Cannot set features while parsing")) (setProperty n v)) := spr_wrong (st "http://www.python.org/sax/properties/interning-dict") (exS [("_parsing", .bool true)]) (by decide +kernel)
def expatX : A := .error (builtinX "ExpatError" [] (cs "syntax error"))
theorem fee_wrong {p : V → O → M V} (l) (b : Bool) (h : look attrsP (p (st "<") none (tell l) (exS [("_parsing", .bool b)])) ≠ look attrsP (feedA (st "<") none (tell l) (exS [("_parsing", .bool b)]))) : ¬FeedLaw p :=
  fun L => no0 (At := FeedAt (st "<") (.bool false)) (m := feedA (st "<") none) feed_iff attrsP _ _ h (L (st "<") none _ (arg_iff.2 rfl))
/-- Each piece is the last one. -/
theorem fee_wrong1 : ¬FeedLaw (fun d f => feedA d (some (dflt f (.bool true)))) := fee_wrong [] true (by decide +kernel)
/-- startDocument comes for each piece. -/
theorem fee_wrong2 : ¬FeedLaw (fun d f => seen "self._parsing" (.bool false) (feedA d f)) := fee_wrong [] true (by decide +kernel)
/-- The error of expat goes out as it is. -/
theorem fee_wrong3 : ¬FeedLaw (fun d f w s => match onParser "Parse" [d, dflt f (.bool false)] w s with | (.error e, t) => (.error e, t) | _ => feedA d f w s) := fee_wrong [expatX] true (by decide +kernel)
/-- An error raises the SAXParseException itself, also when fatalError returns. -/
theorem fee_wrong4 : ¬FeedLaw (fun d f => do let r ← feedA d f; let s : V ← fun _ s => (.ok (.int s.log.length), s); if s = .int 5 then raise (saxX "SAXParseException" []) else return r) := fee_wrong [expatX] true (by decide +kernel)
/-- The mark is set only behind startDocument, so that it is not there after an error of it. -/
theorem fee_wrong5 : ¬FeedLaw (fun d f => tryX (feedA d f) ["ValueError"] fun e => do set "self._parsing" (.bool false); raise e) := fee_wrong [okN, boom] false (by decide +kernel)
theorem flu_wrong {p : M V} (l s) (h : look attrsP (p (tell l) s) ≠ look attrsP (flush (tell l) s)) : ¬L0 FlushAt p := no0 flush_iff attrsP _ _ h
/-- Without a parser it is an error. -/
theorem flu_wrong1 : ¬L0 FlushAt (do let _ ← ex "_parser"; let _ ← onParser "GetReparseDeferralEnabled" []; flush) := flu_wrong [] (exS [("_parser", .none)]) (by decide +kernel)
/-- The deferral comes back as True, whatever it was. -/
theorem flu_wrong2 : ¬L0 FlushAt (relog "SetReparseDeferralEnabled" (fun c => if c.args = [.obj 1, .none] then { c with args := [.obj 1, .bool true] } else c) flush) := flu_wrong [okN] (exS) (by decide +kernel)
/-- After an error the deferral stays off. -/
theorem flu_wrong3 : ¬L0 FlushAt (fun w s => match flush w s with | (.error e, t) => (.error e, { t with log := t.log.dropLast }) | r => r) := flu_wrong [yes_, okN, boom] (exS) (by decide +kernel)
/-- The parse is the last one. -/
theorem flu_wrong4 : ¬L0 FlushAt (relog "Parse" (fun c => { c with args := [.obj 1, bk "", .bool true] }) flush) := flu_wrong [yes_] (exS) (by decide +kernel)
/-- Where close() does nothing for the parser that is there, flush() does nothing too. -/
def FlushAsClose : Prop := ∀ c l w, look attrsP (close w (exS [("_parser", closedV c l)])) = look attrsP (.ok .none, exS [("_parser", closedV c l)]) → look attrsP (flush w (exS [("_parser", closedV c l)])) = look attrsP (.ok .none, exS [("_parser", closedV c l)])
/-- flush() asks a _ClosedParser for GetReparseDeferralEnabled. -/
theorem flushAsClose_refuted : ¬FlushAsClose := fun h => absurd (h (.int 3) (.int 1) (tell []) (by decide +kernel)) (by decide +kernel)
theorem csr_wrong {p : M V} (l) (h : look attrsP (p (tell l) (exS)) ≠ look attrsP (closeSource (tell l) (exS))) : ¬L0 CloseSourceAt p := no0 closeSource_iff attrsP _ _ h
/-- Only the byte stream is closed; the byte stream is closed only when there is no character stream; an error of the first close leaves the second one open. -/
theorem csr_wrong1 : ¬L0 CloseSourceAt (do let v ← ex "_source"; shut v "getByteStream") := csr_wrong [] (by decide +kernel)
theorem csr_wrong2 : ¬L0 CloseSourceAt (do let v ← ex "_source"; let f ← method "getCharacterStream" v []; if f = .none then shut v "getByteStream" else Sv.quiet (method "close" f [])) := csr_wrong [ob 8] (by decide +kernel)
theorem csr_wrong3 : ¬L0 CloseSourceAt (do let v ← ex "_source"; let _ ← shut v "getCharacterStream"; shut v "getByteStream") := csr_wrong [ob 8, boom] (by decide +kernel)
theorem clo_wrong {p : M V} (l s) (h : look attrsP (p (tell l) s) ≠ look attrsP (close (tell l) s)) : ¬L0 CloseAt p := no0 close_iff attrsP _ _ h
/-- Within an external entity the document ends too. -/
theorem clo_wrong1 : ¬L0 CloseAt (seen "object 0" .nil close) := clo_wrong [no_] (exS [] [.int 1]) (by decide +kernel)
/-- After an error the numbers of the place are gone. -/
theorem clo_wrong2 : ¬L0 CloseAt (fun w s => match close w s with | (.error e, t) => (.error e, t.put [(cs "self._parser", .none)]) | r => r) := clo_wrong [no_, boom, .ok (.int 3), .ok (.int 4)] (exS) (by decide +kernel)
/-- The last piece is not marked as the last. -/
theorem clo_wrong3 : ¬L0 CloseAt (relog "self.feed" (fun c => { c with kw := [] }) close) := clo_wrong [no_] (exS) (by decide +kernel)
/-- After an error the source stays open. -/
theorem clo_wrong4 : ¬L0 CloseAt (without "self._close_source" close) := clo_wrong [no_, boom] (exS) (by decide +kernel)
/-- After an error the reader goes on as if it were parsing. -/
theorem clo_wrong5 : ¬L0 CloseAt (fun w s => match close w s with | (.error e, t) => (.error e, t.put [(cs "self._parsing", .bool true)]) | r => r) := clo_wrong [no_, boom] (exS) (by decide +kernel)
theorem rch_wrong {p : M V} (l) (h : look attrsP (p (tell l) (exS)) ≠ look attrsP (resetCont (tell l) (exS))) : ¬L0 ResetContAt p := no0 resetCont_iff attrsP _ _ h
/-- Only the text; the methods of the reader in the place of those of the handler; an error passed over -/
theorem rch_wrong1 : ¬L0 ResetContAt (linkCont "CharacterDataHandler" ".characters") := rch_wrong [ob 7, okN, ob 8] (by decide +kernel)
theorem rch_wrong2 : ¬L0 ResetContAt (sets [("ProcessingInstructionHandler", me "processing_instruction"), ("CharacterDataHandler", me "character_data")]) := rch_wrong [ob 7, okN, ob 8] (by decide +kernel)
theorem rch_wrong3 : ¬L0 ResetContAt (tryX resetCont ["AttributeError"] fun _ => return .none) := rch_wrong [.error (attrX .none "characters")] (by decide +kernel)
theorem rlh_wrong {p : M V} (l s) (h : look attrsP (p (tell l) s) ≠ look attrsP (resetLex (tell l) s)) : ¬L0 ResetLexAt p := no0 resetLex_iff attrsP _ _ h
/-- Without a handler the old ones stay. -/
theorem rlh_wrong1 : ¬L0 ResetLexAt (do let l ← ex "_lex_handler_prop"; if l = .none then return .none else resetLex) := rlh_wrong [] (exS [("_lex_handler_prop", .none)]) (by decide +kernel)
/-- startDTD goes to the parser itself, which gives the system id before the public one. -/
theorem rlh_wrong2 : ¬L0 ResetLexAt (relog "setattr" (fun c => if c.args = [.obj 1, st "StartDoctypeDeclHandler", me "start_doctype_decl"] then { c with args := [.obj 1, st "StartDoctypeDeclHandler", .obj 9] } else c) resetLex) := rlh_wrong [] (exS) (by decide +kernel)
/-- A handler without one of the methods is taken. -/
theorem rlh_wrong3 : ¬L0 ResetLexAt (tryX resetLex ["AttributeError"] fun _ => return .none) := rlh_wrong [.error (attrX .none "comment")] (exS) (by decide +kernel)
theorem res_wrong' {p : M V} (l s) (h : look attrsP (p (tell l) s) ≠ look attrsP (reset (tell l) s)) : ¬L0 ResetAt p := no0 reset_iff attrsP _ _ h
/-- The separator of the namespaces is dropped. -/
theorem rst_wrong1 : ¬L0 ResetAt (relog "expat.ParserCreate" (fun c => { c with args := c.args.take 1 }) reset) := res_wrong' [okN, ob 1] (exS [("_namespaces", .int 1)]) (by decide +kernel)
/-- The interning dict is dropped. -/
theorem rst_wrong2 : ¬L0 ResetAt (relog "expat.ParserCreate" (fun c => { c with kw := [] }) reset) := res_wrong' [okN, ob 1] (exS [("_interning", .obj 8)]) (by decide +kernel)
/-- A parser without SkippedEntityHandler is an error. -/
theorem rst_wrong3 : ¬L0 ResetAt (fun w s => match reset w s with | (r, t) => if t.log.length = 12 then (.error (attrX .none "SkippedEntityHandler"), t) else (r, t)) := res_wrong' ([okN, ob 1] ++ List.replicate 8 okN ++ [.error (attrX .none "SkippedEntityHandler")]) (exS [("_lex_handler_prop", .none)]) (by decide +kernel)
/-- The stack of the entities stays. -/
theorem rst_wrong4 : ¬L0 ResetAt (do let r ← reset; set "self._entity_stack" (refV 0); return r) := res_wrong' [okN, ob 1] (exS [] [.int 1]) (by decide +kernel)
/-- The lexical handler is forgotten. -/
theorem rst_wrong5 : ¬L0 ResetAt (without "self._reset_lex_handler_prop" reset) := res_wrong' ([okN, ob 1] ++ List.replicate 7 okN ++ [yes_]) (exS) (by decide +kernel)
theorem col_wrong {p : M V} (l s) (h : look [] (p (tell l) s) ≠ look [] (column (tell l) s)) : ¬L0 ColumnAt p := no0 column_iff [] _ _ h
/-- For the column and the line: the other default, the other number, and a parser that is closed counts as none -/
theorem col_wrong1 : ¬L0 ColumnAt (do let r ← column; if r = .none then return .int 1 else return r) := col_wrong [] (exS [("_parser", .none)]) (by decide +kernel)
theorem col_wrong2 : ¬L0 ColumnAt line := col_wrong [.ok (.int 3)] (exS) (by decide +kernel)
theorem col_wrong3 : ¬L0 ColumnAt (do let p ← ex "_parser"; if (closedOf p).isSome = true then return .none else column) := col_wrong [] (exS [("_parser", closedV (.int 3) (.int 4))]) (by decide +kernel)
theorem lne_wrong {p : M V} (l s) (h : look [] (p (tell l) s) ≠ look [] (line (tell l) s)) : ¬L0 LineAt p := no0 line_iff [] _ _ h
theorem lne_wrong1 : ¬L0 LineAt (do let p ← ex "_parser"; if p = .none then return .none else line) := lne_wrong [] (exS [("_parser", .none)]) (by decide +kernel)
theorem lne_wrong2 : ¬L0 LineAt column := lne_wrong [.ok (.int 3)] (exS) (by decide +kernel)
theorem lne_wrong3 : ¬L0 LineAt (do let p ← ex "_parser"; if (closedOf p).isSome = true then return .int 1 else line) := lne_wrong [] (exS [("_parser", closedV (.int 3) (.int 4))]) (by decide +kernel)
def idRows : List (String × String) := [("getPublicId", "getSystemId"), ("getSystemId", "getPublicId")]
theorem idW {m : String} {p : List V → M V} (l s) (h : look [] (p [] (tell l) s) ≠ look [] (give "ExpatParser" "_source" m [] (tell l) s)) : ¬Gives "ExpatParser" "_source" m 0 p := fun L => no0 (At := GiveAt "ExpatParser" "_source" m []) (m := give "ExpatParser" "_source" m []) give_iff [] _ _ h (L [] rfl)
/-- For both ids: the other one; the answer dropped; None without a source -/
theorem ids_wrong1 : ∀ x ∈ idRows, ¬Gives "ExpatParser" "_source" x.1 0 (give "ExpatParser" "_source" x.2) := fun x h => idW [] (exS) ((by decide +kernel : ∀ x ∈ idRows, look [] (give "ExpatParser" "_source" x.2 [] (tell []) (exS)) ≠ look [] (give "ExpatParser" "_source" x.1 [] (tell []) (exS))) x h)
theorem ids_wrong2 : ∀ x ∈ idRows, ¬Gives "ExpatParser" "_source" x.1 0 (pass "ExpatParser" "_source" x.1) := fun x h => idW [.ok (st "i")] (exS) ((by decide +kernel : ∀ x ∈ idRows, look [] (pass "ExpatParser" "_source" x.1 [] (tell [.ok (st "i")]) (exS)) ≠ look [] (give "ExpatParser" "_source" x.1 [] (tell [.ok (st "i")]) (exS))) x h)
theorem ids_wrong3 : ∀ x ∈ idRows, ¬Gives "ExpatParser" "_source" x.1 0 (fun l => tryX (give "ExpatParser" "_source" x.1 l) ["AttributeError"] fun _ => return .none) := fun x h => idW [] (exS [("_source", .none)]) ((by decide +kernel :
  ∀ x ∈ idRows, look [] (tryX (give "ExpatParser" "_source" x.1 []) ["AttributeError"] (fun _ => return .none) (tell []) (exS [("_source", .none)])) ≠ look [] (give "ExpatParser" "_source" x.1 [] (tell []) (exS [("_source", .none)]))) x h)

/-! ### The handlers -/
def handRows : List (String × String × Nat) := [("_cont_handler", "endElement", 1), ("_cont_handler", "processingInstruction", 2), ("_cont_handler", "characters", 1), ("_cont_handler", "startPrefixMapping", 2), ("_cont_handler", "endPrefixMapping", 1)]
def hp (x : String × String × Nat) (l : List V) : M V := pass "ExpatParser" x.1 x.2.1 l
def hg (x : String × String × Nat) (l : List V) : M V := give "ExpatParser" x.1 x.2.1 l
theorem handW {x : String × String × Nat} {p : List V → M V} {v} (d : look [] (p (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v))) : ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 p := fun L => no0 (At := PassAt "ExpatParser" x.1 x.2.1 (ints x.2.2)) (m := hp x (ints x.2.2)) pass_iff [] _ _ d (L _ ints_len)
/-- As pass_wrong1 to 5: the answer given; silence without a handler; the last argument dropped; the other order; the method of another row -/
theorem hand_wrong1 : ∀ x ∈ handRows, ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 (hg x) := fun x h => handW (v := .obj 1) ((by decide +kernel : ∀ x ∈ handRows, look [] (hg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)
theorem hand_wrong2 : ∀ x ∈ handRows, ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 (fun l => tryX (hp x l) ["AttributeError"] fun _ => return .none) := fun x h => handW (v := .none) ((by decide +kernel : ∀ x ∈ handRows, look [] (tryX (hp x (ints x.2.2)) ["AttributeError"] (fun _ => return .none) (tell [.ok (.int 7)]) (onH x.1 .none)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 .none))) x h)
theorem hand_wrong3 : ∀ x ∈ handRows, ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 (fun l => hp x l.dropLast) := fun x h => handW (v := .obj 1) ((by decide +kernel : ∀ x ∈ handRows, look [] (hp x (ints x.2.2).dropLast (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)
theorem hand_wrong4 : ∀ x ∈ handRows, 1 < x.2.2 → ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 (fun l => hp x l.reverse) := fun x h g => handW (v := .obj 1) ((by decide +kernel : ∀ x ∈ handRows, 1 < x.2.2 → look [] (hp x (ints x.2.2).reverse (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h g)
theorem hand_wrong5 : ∀ x ∈ handRows, ∀ z ∈ handRows, x.2.1 ≠ z.2.1 → ¬Passes "ExpatParser" x.1 x.2.1 x.2.2 (hp (x.1, z.2)) := fun x h z g a => handW (v := .obj 1) ((by decide +kernel : ∀ x ∈ handRows, ∀ z ∈ handRows, x.2.1 ≠ z.2.1 → look [] (hp (x.1, z.2) (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (hp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h z g a)
theorem ste_wrong {p : V → V → M V} (l) (h : look [] (p (st "e") (.obj 7) (tell l) (exS)) ≠ look [] (startEl (st "e") (.obj 7) (tell l) (exS))) : ¬L2 StartElAt p := no2 startEl_iff (st "e") (.obj 7) [] _ _ h
/-- The attributes go on without an AttributesImpl; they are dropped; the answer is given. -/
theorem ste_wrong1 : ¬L2 StartElAt (fun n a => do let f ← give "ExpatParser" "_cont_handler" ".startElement" []; Sv.quiet (callK f [n, a] [])) := ste_wrong [ob 8, ob 9] (by decide +kernel)
theorem ste_wrong2 : ¬L2 StartElAt (fun n _ => startEl n (dictV [])) := ste_wrong [ob 8, ob 9] (by decide +kernel)
theorem ste_wrong3 : ¬L2 StartElAt (fun n a => do let f ← give "ExpatParser" "_cont_handler" ".startElement" []; let a ← call "AttributesImpl" [a]; callK f [n, a] []) := ste_wrong [ob 8, ob 9, .ok (.int 1)] (by decide +kernel)
theorem snx_wrong {p : Nat → V → V → M V} (n : String) (a : List (String × String)) (h : look [] (p 5 (st n) (ents a) (tell [ob 8, ob 9]) (exS)) ≠ look [] (startElNS 5 (st n) (ents a) (tell [ob 8, ob 9]) (exS))) : ¬StartNSLaw' p :=
  fun L => no0 (At := StartElNSAt 5 (st n) (ents a)) (m := startElNS 5 (st n) (ents a)) startElNS_iff [] _ _ h ((L (st n) (ents a)).1 5)
def onArgs (f : String) (g : List V → List V) (p : Nat → V → V → M V) : Nat → V → V → M V := fun n k a => relog f (fun c => { c with args := g c.args }) (p n k a)
/-- A name without a namespace has '' for it, and not None. -/
theorem snx_wrong1 : ¬StartNSLaw' (onArgs "call" (fun l => l.map fun v => if v = Dt.tupleV [.none, st "e"] then Dt.tupleV [st "", st "e"] else v) startElNS) := snx_wrong "e" [] (by decide +kernel)
/-- The prefix stays in the pair. -/
theorem snx_wrong2 : ¬StartNSLaw' (onArgs "call" (fun l => l.map fun v => if v = Dt.tupleV [st "u", st "e"] then Dt.tupleV [st "u", st "e", st "p"] else v) startElNS) := snx_wrong "u e p" [] (by decide +kernel)
/-- The qualified name is the name alone, or stands in the wrong order. -/
theorem snx_wrong3 : ¬StartNSLaw' (onArgs "AttributesNSImpl" (fun l => l.map fun v => if v = dictV [(Dt.tupleV [st "u", st "a"], st "p:a")] then dictV [(Dt.tupleV [st "u", st "a"], st "a")] else v) startElNS) := snx_wrong "e" [("u a p", "1")] (by decide +kernel)
theorem snx_wrong4 : ¬StartNSLaw' (onArgs "AttributesNSImpl" (fun l => l.map fun v => if v = dictV [(Dt.tupleV [st "u", st "a"], st "p:a")] then dictV [(Dt.tupleV [st "u", st "a"], st "a:p")] else v) startElNS) := snx_wrong "e" [("u a p", "1")] (by decide +kernel)
/-- The attributes are dropped; the qualified name of the element is given where the body gives None. -/
theorem snx_wrong5 : ¬StartNSLaw' (fun n k _ => startElNS n k (dictV [])) := snx_wrong "e" [("a", "1")] (by decide +kernel)
theorem snx_wrong6 : ¬StartNSLaw' (fun n k a => onArgs "call" (fun l => l.map fun v => if v = .none then k else v) startElNS n k a) := snx_wrong "e" [] (by decide +kernel)
theorem enx_wrong {p : V → M V} (n : String) (h : look [] (p (st n) (tell []) (exS)) ≠ look [] (endElNS (st n) (tell []) (exS))) : ¬L1 EndElNSAt p := no1 endElNS_iff (st n) [] _ _ h
theorem enx_wrong1 : ¬L1 EndElNSAt (fun n => pass "ExpatParser" "_cont_handler" "endElementNS" [n, .none]) := enx_wrong "e" (by decide +kernel)
theorem enx_wrong2 : ¬L1 EndElNSAt (fun n => do let l ← splitL n; pass "ExpatParser" "_cont_handler" "endElementNS" [Dt.tupleV l.2, .none]) := enx_wrong "u e p" (by decide +kernel)
theorem enx_wrong3 : ¬L1 EndElNSAt (fun n => do let l ← splitL n; pass "ExpatParser" "_cont_handler" "endElementNS" [pairOf n l.2, n]) := enx_wrong "u e" (by decide +kernel)
/-- For the three with the ids in another order: the order of expat; base in the place of a dropped argument; silence for a handler without the method -/
theorem dtd_wrong {p : V → V → V → V → M V} (l) (h : look [] (p (.int 1) (.int 2) (.int 3) (.int 4) (tell l) (exS)) ≠ look [] (startDoctype (.int 1) (.int 2) (.int 3) (.int 4) (tell l) (exS))) : ¬DoctypeLaw p :=
  fun L => no0 (At := PassAt "ExpatParser" "_lex_handler_prop" "startDTD" [.int 1, .int 3, .int 2]) (m := startDoctype (.int 1) (.int 2) (.int 3) (.int 4)) pass_iff [] _ _ h (L _ _ _ _)
theorem dtd_wrong1 : ¬DoctypeLaw (fun a b c d => startDoctype a c b d) := dtd_wrong [] (by decide +kernel)
theorem dtd_wrong2 : ¬DoctypeLaw (fun a b c d => pass "ExpatParser" "_lex_handler_prop" "startDTD" [a, c, b, d]) := dtd_wrong [] (by decide +kernel)
theorem dtd_wrong3 : ¬DoctypeLaw (fun a b c d => tryX (startDoctype a b c d) ["AttributeError"] fun _ => return .none) := dtd_wrong [.error (attrX .none "startDTD")] (by decide +kernel)
def dtdS : S := have_ [("self._dtd_handler", .obj 1)]
theorem unp_wrong {p : V → V → V → V → V → M V} (l) (h : look [] (p (.int 1) (.int 2) (.int 3) (.int 4) (.int 5) (tell l) dtdS) ≠ look [] (unparsedDecl (.int 1) (.int 2) (.int 3) (.int 4) (.int 5) (tell l) dtdS)) : ¬UnparsedLaw p :=
  fun L => no0 (At := PassAt "ExpatParser" "_dtd_handler" "unparsedEntityDecl" [.int 1, .int 4, .int 3, .int 5]) (m := unparsedDecl (.int 1) (.int 2) (.int 3) (.int 4) (.int 5)) pass_iff [] _ _ h (L _ _ _ _ _)
theorem unp_wrong1 : ¬UnparsedLaw (fun a b c d e => unparsedDecl a b d c e) := unp_wrong [] (by decide +kernel)
theorem unp_wrong2 : ¬UnparsedLaw (fun a b c _ e => unparsedDecl a b c b e) := unp_wrong [] (by decide +kernel)
theorem unp_wrong3 : ¬UnparsedLaw (fun a b c d e => tryX (unparsedDecl a b c d e) ["AttributeError"] fun _ => return .none) := unp_wrong [.error (attrX .none "unparsedEntityDecl")] (by decide +kernel)
theorem not_wrong {p : V → V → V → V → M V} (l) (h : look [] (p (.int 1) (.int 2) (.int 3) (.int 4) (tell l) dtdS) ≠ look [] (notationDecl (.int 1) (.int 2) (.int 3) (.int 4) (tell l) dtdS)) : ¬NotationLaw p :=
  fun L => no0 (At := PassAt "ExpatParser" "_dtd_handler" "notationDecl" [.int 1, .int 4, .int 3]) (m := notationDecl (.int 1) (.int 2) (.int 3) (.int 4)) pass_iff [] _ _ h (L _ _ _ _)
theorem not_wrong1 : ¬NotationLaw (fun a b c d => notationDecl a b d c) := not_wrong [] (by decide +kernel)
theorem not_wrong2 : ¬NotationLaw (fun a b c _ => notationDecl a b c b) := not_wrong [] (by decide +kernel)
theorem not_wrong3 : ¬NotationLaw (fun a b c d => tryX (notationDecl a b c d) ["AttributeError"] fun _ => return .none) := not_wrong [.error (attrX .none "notationDecl")] (by decide +kernel)
def onS : S := exS [("_external_ges", .int 1)]
theorem ent_wrong' {p : Nat → V → V → V → V → M V} (l s) (h : look attrsP (p 5 (.int 1) (.int 2) (.int 3) (.int 4) (tell l) s) ≠ look attrsP (entityRef 5 (.int 1) (.int 2) (.int 3) (.int 4) (tell l) s)) : ¬EntityLaw p :=
  fun L => no0 (At := EntityRefAt 5 (.int 1) (.int 2) (.int 3) (.int 4)) (m := entityRef 5 (.int 1) (.int 2) (.int 3) (.int 4)) entityRef_iff attrsP _ _ h ((L _ _ _ _).1 5)
/-- resolveEntity, getSystemId, the source, the parser of the entity -/
def entA (rest : List A) : List A := [ob 7, .ok (st "i"), ob 8, ob 9] ++ rest
/-- Entities are read although the feature is off. -/
theorem enr_wrong1 : ¬EntityLaw (fun n a b c d => seen "self._external_ges" (.int 1) (entityRef n a b c d)) := ent_wrong' [] (exS) (by decide +kernel)
/-- The system id comes before the public id. -/
theorem enr_wrong2 : ¬EntityLaw (fun n a b c d => entityRef n a b d c) := ent_wrong' (entA [boom]) onS (by decide +kernel)
/-- The base of expat is the base of the source. -/
theorem enr_wrong3 : ¬EntityLaw (fun n a b c d => relog "saxutils.prepare_input_source" (fun k => if k.args = [.obj 7, st "i"] then { k with args := [.obj 7, b] } else k) (entityRef n a b c d)) := ent_wrong' (entA [boom]) onS (by decide +kernel)
/-- An error of the entity goes out. -/
theorem enr_wrong4 : ¬EntityLaw (fun n a b c d w s => match entityRef n a b c d w s with | (.ok (.int 0), t) => (.error (valueX "x"), t) | r => r) := ent_wrong' (entA [boom]) onS (by decide +kernel)
/-- After an error the parser and the source of the document come back, and the stack is empty again: this is what the body does not do. -/
theorem enr_wrong5 : ¬EntityLaw (fun n a b c d => do let r ← entityRef n a b c d; if r = .int 0 then do let _ ← popped; return r else return r) := ent_wrong' (entA [boom]) onS (by decide +kernel)
/-- After an entity that was read the reader stays with it. -/
theorem enr_wrong6 : ¬EntityLaw (fun n a b c d => do let r ← entityRef n a b c d; if r = .int 1 then do let _ ← keep [("self._parser", .obj 9), ("self._source", .obj 8)]; return r else return r) := ent_wrong' (entA [ob 8, okN, ob 10, ob 11, .ok (bk "")]) onS (by decide +kernel)
theorem ski_wrong {p : V → V → M V} (n b) (h : look [] (p n b (tell []) (exS)) ≠ look [] (skipped n b (tell []) (exS))) : ¬L2 SkippedAt p := no2 skipped_iff n b [] _ _ h
/-- The % is dropped; it is there for each entity; a & for a general entity -/
theorem ski_wrong1 : ¬L2 SkippedAt (fun n _ => skipped n (.bool false)) := ski_wrong (st "e") (.bool true) (by decide +kernel)
theorem ski_wrong2 : ¬L2 SkippedAt (fun n _ => skipped n (.bool true)) := ski_wrong (st "e") (.bool false) (by decide +kernel)
theorem ski_wrong3 : ¬L2 SkippedAt (fun n b => do let m ← ifV b (return n) (addM (st "&") n); skipped m b) := ski_wrong (st "e") (.bool false) (by decide +kernel)
theorem cre_wrong {p : List V → List (T × V) → M V} (l kw a) (h : look [] (p l kw (tell a) e0) ≠ look [] (createParser l kw (tell a) e0)) : ¬CreateLaw p := fun L => h (congrArg (look []) (L _ _ _ _))
theorem cre_wrong1 : ¬CreateLaw (fun _ kw => createParser [] kw) := cre_wrong [.int 1] [] [] (by decide +kernel)
theorem cre_wrong2 : ¬CreateLaw (fun l _ => createParser l []) := cre_wrong [] [(cs "bufsize", .int 1)] [] (by decide +kernel)
theorem cre_wrong3 : ¬CreateLaw (fun l kw => tryX (createParser l kw) ["TypeError"] fun _ => createParser [] []) := cre_wrong [.int 1] [] [.error (typeX [])] (by decide +kernel)
theorem mox_wrong {p : V → M V} (n l) (d : look [] (p n (tell l) e0) ≠ look [] (moduleAttr "xml.sax.expatreader" "0.20" n (tell l) e0)) : ¬L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") p := no1 moduleAttr_iff n [] _ _ d
/-- The version of handler.py; no warning; the name of another module; another version for the removal -/
theorem mox_wrong1 : ¬L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") (moduleAttr "xml.sax.expatreader" "2.0beta") := mox_wrong (st "version") [] (by decide +kernel)
theorem mox_wrong2 : ¬L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") (without "_deprecated" ∘ moduleAttr "xml.sax.expatreader" "0.20") := mox_wrong (st "version") [] (by decide +kernel)
theorem mox_wrong3 : ¬L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") (moduleAttr "expatreader" "0.20") := mox_wrong (st "x") [] (by decide +kernel)
theorem mox_wrong4 : ¬L1 (ModuleAttrAt "xml.sax.expatreader" "0.20") (relog "_deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 21])] }) ∘ moduleAttr "xml.sax.expatreader" "0.20") := mox_wrong (st "version") [] (by decide +kernel)

/-! ### Lib/xml/sax/__init__.py -/
theorem pai_wrong {p : V → V → O → M V} (e l) (h : look [] (p (.obj 1) (.obj 2) e (tell l) e0) ≠ look [] (parseA (.obj 1) (.obj 2) e (tell l) e0)) : ¬ParseLaw ParseItAt p :=
  fun L => no0 (At := ParseItAt (.obj 1) (.obj 2) (dflt e (cls "the default ErrorHandler"))) (m := parseA (.obj 1) (.obj 2) e) parseIt_iff [] _ _ h (L _ _ e _ (arg_iff.2 rfl))
/-- The error handler is dropped; None becomes a new ErrorHandler(), as in parseString; the reader is given; an error is passed over. -/
theorem pai_wrong1 : ¬ParseLaw ParseItAt (fun v h _ => parseA v h none) := pai_wrong (some (.obj 3)) [ob 9] (by decide +kernel)
theorem pai_wrong2 : ¬ParseLaw ParseItAt (fun v h e => if e = some .none then do let e ← call "ErrorHandler"; parseA v h (some e) else parseA v h e) := pai_wrong (some .none) [ob 9] (by decide +kernel)
theorem pai_wrong3 : ¬ParseLaw ParseItAt (fun v h e => do let p ← ready h (dflt e (cls "the default ErrorHandler")); let _ ← method "parse" p [v]; return p) := pai_wrong none [ob 9] (by decide +kernel)
theorem pai_wrong4 : ¬ParseLaw ParseItAt (fun v h e => tryX (parseA v h e) ["ValueError"] fun _ => return .none) := pai_wrong none [boom] (by decide +kernel)
theorem pas_wrong {p : V → V → O → M V} (v e l) (h : look [] (p v (.obj 2) e (tell l) e0) ≠ look [] (stringA v (.obj 2) e (tell l) e0)) : ¬ParseLaw ParseStringAt p :=
  fun L => no0 (At := ParseStringAt v (.obj 2) (dflt e (cls "the default ErrorHandler"))) (m := stringA v (.obj 2) e) parseString_iff [] _ _ h (L _ _ e _ (arg_iff.2 rfl))
/-- None goes on as it is; a text goes to a byte stream; the text is the system id of the source. -/
theorem pas_wrong1 : ¬ParseLaw ParseStringAt (fun v h e => if e = some .none then do let p ← ready h .none; let i ← call "InputSource"; let f ← method ".setCharacterStream" i []; let b ← call "io.StringIO" [v]; let _ ← callK f [b] []; Sv.quiet (method "parse" p [i]) else stringA v h e) := pas_wrong (st "a") (some .none) [ob 9] (by decide +kernel)
theorem pas_wrong2 : ¬ParseLaw ParseStringAt (fun v h e => relog "io.StringIO" (fun c => { c with fn := cs "io.BytesIO" }) (stringA v h e)) := pas_wrong (st "a") none [ob 9, okN, okN, ob 8, ob 7] (by decide +kernel)
theorem pas_wrong3 : ¬ParseLaw ParseStringAt (fun v h e => parseA v h e) := pas_wrong (st "a") none [ob 9, okN, okN, ob 8, ob 7] (by decide +kernel)
def lstS : S := have_ [("default_parser_list", V.list [st "d"])]
def impA : A := .error (builtinX "ImportError" [] (cs "m"))
def notA : A := .error (saxX "SAXReaderNotAvailable" [])
theorem mak_wrong {p : O → M V} (v l) (h : look [] (p v (tell l) lstS) ≠ look [] (makeA v (tell l) lstS)) : ¬MakeLaw p := fun L => no0 (At := MakeParserAt (dflt v (Dt.tupleV []))) (m := makeA v) makeParser_iff [] _ _ h (L v _ (arg_iff.2 rfl))
/-- The list of the caller is dropped. -/
theorem mak_wrong1 : ¬MakeLaw (fun _ => makeA none) := mak_wrong (some (V.list [st "a"])) [ob 1] (by decide +kernel)
/-- The defaults come first. -/
theorem mak_wrong2 : ¬MakeLaw (fun l => fun w s => match defaults s, listOf (dflt l .nil) with | some d, some l => firstOf (d ++ l) w s | _, _ => makeA l w s) := mak_wrong (some (V.list [st "a"])) [ob 1] (by decide +kernel)
/-- An ImportError within a module that is there is passed over. -/
theorem mak_wrong3 : ¬MakeLaw (fun l => tryX (makeA l) ["ImportError"] fun _ => raise noParsers) := mak_wrong none [impA, yes_] (by decide +kernel)
/-- The first failure ends the search. -/
theorem mak_wrong4 : ¬MakeLaw (fun l w s => match makeA l w s with | (r, t) => if t.log.length = 2 then (.error (saxX "SAXReaderNotAvailable" []), { t with log := t.log.take 1 }) else (r, t)) := mak_wrong (some (V.list [st "a"])) [notA, ob 1] (by decide +kernel)
/-- None when no parser is found -/
theorem mak_wrong5 : ¬MakeLaw (fun l => tryX (makeA l) ["SAXReaderNotAvailable"] fun _ => return .none) := mak_wrong none [notA] (by decide +kernel)
theorem crp_wrong {p : V → M V} (l) (h : look [] (p (st "a.b") (tell l) e0) ≠ look [] (createIt (st "a.b") (tell l) e0)) : ¬L1 CreateItAt p := no1 createIt_iff (st "a.b") [] _ _ h
/-- The list of names is dropped, so that the package a comes and not a.b; the module is given; its errors are passed over. -/
theorem crp_wrong1 : ¬L1 CreateItAt (fun n => relog "__import__" (fun c => { c with args := c.args.take 1 }) (createIt n)) := crp_wrong [ob 1] (by decide +kernel)
theorem crp_wrong2 : ¬L1 CreateItAt (fun n => call "__import__" [n, dictV [], dictV [], V.list [st "create_parser"]]) := crp_wrong [ob 1] (by decide +kernel)
theorem crp_wrong3 : ¬L1 CreateItAt (fun n => tryX (createIt n) ["ImportError"] fun _ => return .none) := crp_wrong [impA] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
