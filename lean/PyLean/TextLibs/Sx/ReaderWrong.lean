import PyLean.TextLibs.Sv.Wrong
import PyLean.TextLibs.Sx.Reader

/-! The laws of Sx/Reader.lean (Lib/xml/sax: handler.py, _exceptions.py, xmlreader.py and XMLFilterBase) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws of the short bodies. The list l has the arguments behind self in their order. -/
/-- A constant body with k arguments: the same result r for all of them and in all states; nothing is asked and nothing changes. -/
def Fixed (k : Nat) (r : Except X V) (p : List V → M V) : Prop := ∀ l, l.length = k → ∀ w s, p l w s = (r, s)
def fixed (r : Except X V) (_ : List V) : M V := fun _ s => (r, s)
theorem fixed_law {k r} : Fixed k r (fixed r) := fun _ _ _ _ => rfl
def nothing : Except X V := .ok .none
def missing (t : String) : Except X V := .error (notImplemented t)
/-- A setter: the argument, whatever it is, becomes the attribute n; nothing is asked, and the answer is None. -/
def Sets (n : String) (p : V → M V) : Prop := ∀ v w s, p v w s = (.ok .none, s.put [(cs n, v)])
def setsA (n : String) (v : V) : M V := keep [(n, v)]
/-- A getter of the class c: the attribute n as it is, the same object, or the AttributeError; nothing else is asked, and nothing changes. -/
def Gets (c n : String) (p : M V) : Prop := L0 (FieldAt c n) p
/-- The call of the method m of what stands under self.a, with the k arguments in the same order, whose answer is dropped -/
def Passes (c a m : String) (k : Nat) (p : List V → M V) : Prop := ∀ l, l.length = k → L0 (PassAt c a m l) (p l)
/-- The same, where the answer is given -/
def Gives (c a m : String) (k : Nat) (p : List V → M V) : Prop := ∀ l, l.length = k → L0 (GiveAt c a m l) (p l)
theorem passes {c a m k} : Passes c a m k (pass c a m) := fun _ _ _ _ => pass_iff.2 rfl
theorem gives {c a m k} : Gives c a m k (give c a m) := fun _ _ _ _ => give_iff.2 rfl
theorem gets {c n} : Gets c n (field c n) := fun _ _ => field_iff.2 rfl
theorem setsL {n} : Sets n (setsA n) := fun _ _ _ => rfl
/-- An unknown name of a feature or a property; behind it stand k arguments that are not looked at. -/
def Unknown (what : String) (k : Nat) (p : V → List V → M V) : Prop := ∀ n l, l.length = k → L0 (UnknownAt what n) (p n l)
theorem unknowns {what k} : Unknown what k (fun n _ => unknown what n) := fun _ _ _ _ _ => unknown_iff.2 rfl

/-! ### The laws of handler.py -/
/-- EntityResolver.resolveEntity(publicId, systemId): the second one -/
def ResolveLaw (p : V → V → M V) : Prop := ∀ a b w s, p a b w s = (.ok b, s)
def resolve (_ systemId : V) : M V := return systemId
/-- ContentHandler(): no locator yet -/
def LocatorInitLaw (p : M V) : Prop := ∀ w s, p w s = (.ok .none, s.put [(cs "self._locator", .none)])
def locatorInit : M V := setsA "self._locator" .none
/-- The two of ErrorHandler that raise, warning, __init__ and setDocumentLocator of ContentHandler, its twelve empty methods in the order of the file, the two of DTDHandler, resolveEntity, the five of LexicalHandler, __getattr__ of the module -/
def HandlerHere : Prop := L1 RaiseAt raiseIt ∧ L1 RaiseAt raiseIt ∧ L1 WarnAt warn ∧ LocatorInitLaw locatorInit ∧ Sets "self._locator" (setsA "self._locator") ∧
  Fixed 0 nothing (fixed nothing) ∧ Fixed 0 nothing (fixed nothing) ∧ Fixed 2 nothing (fixed nothing) ∧ Fixed 1 nothing (fixed nothing) ∧ Fixed 2 nothing (fixed nothing) ∧ Fixed 1 nothing (fixed nothing) ∧ Fixed 3 nothing (fixed nothing) ∧ Fixed 2 nothing (fixed nothing) ∧ Fixed 1 nothing (fixed nothing) ∧ Fixed 1 nothing (fixed nothing) ∧ Fixed 2 nothing (fixed nothing) ∧ Fixed 1 nothing (fixed nothing) ∧
  Fixed 3 nothing (fixed nothing) ∧ Fixed 4 nothing (fixed nothing) ∧ ResolveLaw resolve ∧ Fixed 1 nothing (fixed nothing) ∧ Fixed 3 nothing (fixed nothing) ∧ Fixed 0 nothing (fixed nothing) ∧ Fixed 0 nothing (fixed nothing) ∧ Fixed 0 nothing (fixed nothing) ∧
  L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (moduleAttr "xml.sax.handler" "2.0beta")
theorem handlerHere : HandlerHere := ⟨fun _ _ _ => raiseIt_iff.2 rfl, fun _ _ _ => raiseIt_iff.2 rfl, fun _ _ _ => warn_iff.2 rfl, fun _ _ => rfl, setsL, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law,
  fixed_law, fixed_law, fun _ _ _ _ => rfl, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fun _ _ _ => moduleAttr_iff.2 rfl⟩
/-! ### The laws of _exceptions.py -/
/-- SAXException(msg, exception=None) -/
def SaxInitLaw (p : V → O → M V) : Prop := ∀ m e e', Arg e V.none e' → ∀ w s, p m e w s = (.ok .none, told [("self._msg", m), ("self._exception", e'), ("self.args", Dt.tupleV [m])] s)
def saxInitA (m : V) (e : O) : M V := saxInit m (dflt e .none)
def noItem : Except X V := .error (builtinX "AttributeError" [] (cs "__getitem__"))
def ParseInitLaw (p : V → V → V → M V) : Prop := ∀ m e l, L0 (ParseInitAt m e l) (p m e l)
/-- In the order of the file: the five of SAXException, the six of SAXParseException -/
def ExceptionsHere : Prop := SaxInitLaw saxInitA ∧ Gets "SAXException" "_msg" (field "SAXException" "_msg") ∧ Gets "SAXException" "_exception" (field "SAXException" "_exception") ∧ Gets "SAXException" "_msg" (field "SAXException" "_msg") ∧ Fixed 1 noItem (fixed noItem) ∧
  ParseInitLaw parseInit ∧ Gets "SAXParseException" "_colnum" (field "SAXParseException" "_colnum") ∧ Gets "SAXParseException" "_linenum" (field "SAXParseException" "_linenum") ∧ Gives "SAXParseException" "_locator" "getPublicId" 0 (give "SAXParseException" "_locator" "getPublicId") ∧
  Gets "SAXParseException" "_systemId" (field "SAXParseException" "_systemId") ∧ L0 ParseStrAt parseStr
theorem exceptionsHere : ExceptionsHere := ⟨fun _ _ _ a _ _ => by rw [arg_iff.1 a]; rfl, gets, gets, gets, fixed_law, fun _ _ _ _ _ => parseInit_iff.2 rfl, gets, gets, gives, gets, fun _ _ => parseStr_iff.2 rfl⟩
/-! ### The laws of XMLReader, IncrementalParser, Locator and _test -/
/-- IncrementalParser(bufsize=2**16) -/
def IncrInitLaw (p : O → M V) : Prop := ∀ b b', Arg b (.int 65536) b' → L0 (IncrInitAt b') (p b)
def incrInitA (b : O) : M V := incrInit (dflt b (.int 65536))
def noLocale : Except X V := .error (saxX "SAXNotSupportedException" (cs "Locale support not implemented"))
def minusOne : Except X V := .ok (.int (-1))
/-- In the order of the file: the fifteen of XMLReader, the six of IncrementalParser, the four of Locator, _test -/
def ReaderHere : Prop := L0 ReaderInitAt readerInit ∧ Fixed 1 (missing "This method must be implemented!") (fixed (missing "This method must be implemented!")) ∧
  Gets "XMLReader" "_cont_handler" (field "XMLReader" "_cont_handler") ∧ Sets "self._cont_handler" (setsA "self._cont_handler") ∧
  Gets "XMLReader" "_dtd_handler" (field "XMLReader" "_dtd_handler") ∧ Sets "self._dtd_handler" (setsA "self._dtd_handler") ∧
  Gets "XMLReader" "_ent_handler" (field "XMLReader" "_ent_handler") ∧ Sets "self._ent_handler" (setsA "self._ent_handler") ∧
  Gets "XMLReader" "_err_handler" (field "XMLReader" "_err_handler") ∧ Sets "self._err_handler" (setsA "self._err_handler") ∧
  Fixed 1 noLocale (fixed noLocale) ∧ Unknown "Feature" 0 (fun n _ => unknown "Feature" n) ∧ Unknown "Feature" 1 (fun n _ => unknown "Feature" n) ∧ Unknown "Property" 0 (fun n _ => unknown "Property" n) ∧ Unknown "Property" 1 (fun n _ => unknown "Property" n) ∧
  IncrInitLaw incrInitA ∧ Each1 (IncrParseAt "IncrementalParser") (incrParse "IncrementalParser") ∧ Fixed 1 (missing "This method must be implemented!") (fixed (missing "This method must be implemented!")) ∧ Fixed 1 (missing "prepareParser must be overridden!") (fixed (missing "prepareParser must be overridden!")) ∧
  Fixed 0 (missing "This method must be implemented!") (fixed (missing "This method must be implemented!")) ∧ Fixed 0 (missing "This method must be implemented!") (fixed (missing "This method must be implemented!")) ∧
  Fixed 0 minusOne (fixed minusOne) ∧ Fixed 0 minusOne (fixed minusOne) ∧ Fixed 0 nothing (fixed nothing) ∧ Fixed 0 nothing (fixed nothing) ∧ L0 TestAt testAll
theorem readerHere : ReaderHere := ⟨fun _ _ => readerInit_iff.2 rfl, fixed_law, gets, setsL, gets, setsL, gets, setsL, gets, setsL, fixed_law, unknowns, unknowns, unknowns, unknowns, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact incrInit_iff.2 rfl,
  ⟨fun _ _ _ _ => incrParse_iff.2 rfl, fun v => incrParse_settled _ v⟩, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fixed_law, fun _ _ => testAll_iff.2 rfl⟩
/-! ### The laws of InputSource -/
/-- InputSource(system_id=None): the system id, and None for the four others -/
def sourceMade (v : V) : List (String × V) := [("self._InputSource__system_id", v), ("self._InputSource__public_id", .none), ("self._InputSource__encoding", .none), ("self._InputSource__bytefile", .none), ("self._InputSource__charfile", .none)]
def SourceLaw (p : O → M V) : Prop := ∀ a a', Arg a V.none a' → ∀ w s, p a w s = (.ok .none, told (sourceMade a') s)
def sourceA (a : O) : M V := keep (sourceMade (dflt a .none))
/-- In the order of the file: __init__, and the setter and the getter of the public id, the system id, the encoding, the byte stream and the character stream -/
def SourceHere : Prop := SourceLaw sourceA ∧
  Sets "self._InputSource__public_id" (setsA "self._InputSource__public_id") ∧ Gets "InputSource" "_InputSource__public_id" (field "InputSource" "_InputSource__public_id") ∧
  Sets "self._InputSource__system_id" (setsA "self._InputSource__system_id") ∧ Gets "InputSource" "_InputSource__system_id" (field "InputSource" "_InputSource__system_id") ∧
  Sets "self._InputSource__encoding" (setsA "self._InputSource__encoding") ∧ Gets "InputSource" "_InputSource__encoding" (field "InputSource" "_InputSource__encoding") ∧
  Sets "self._InputSource__bytefile" (setsA "self._InputSource__bytefile") ∧ Gets "InputSource" "_InputSource__bytefile" (field "InputSource" "_InputSource__bytefile") ∧
  Sets "self._InputSource__charfile" (setsA "self._InputSource__charfile") ∧ Gets "InputSource" "_InputSource__charfile" (field "InputSource" "_InputSource__charfile")
theorem sourceHere : SourceHere := ⟨fun _ _ a _ _ => by rw [arg_iff.1 a]; rfl, setsL, gets, setsL, gets, setsL, gets, setsL, gets, setsL, gets⟩
/-! ### The laws of AttributesImpl and AttributesNSImpl -/
def Asks (c a f : String) (p : List V → M V) (k : Nat) : Prop := ∀ l, l.length = k → L0 (AsksAt c a f l) (p l)
theorem askss {c a f k} : Asks c a f (asks c a f) k := fun _ _ _ _ => asks_iff.2 rfl
/-- get(name, alternative=None) -/
def GetLaw (p : V → O → M V) : Prop := ∀ n a a', Arg a V.none a' → L0 (AsksAt "AttributesImpl" "_attrs" "get" [n, a']) (p n a)
def getAt (n : V) (a : O) : M V := asks "AttributesImpl" "_attrs" "get" [n, dflt a .none]
def NSInitLaw (p : V → V → M V) : Prop := ∀ a q w s, p a q w s = (.ok .none, told [("self._attrs", a), ("self._qnames", q)] s)
def nsInit (a q : V) : M V := keep [("self._attrs", a), ("self._qnames", q)]
def cdata : Except X V := .ok (st "CDATA")
/-- In the order of the file: the seventeen of AttributesImpl -/
def AttrsHere : Prop := Sets "self._attrs" (setsA "self._attrs") ∧ Asks "AttributesImpl" "_attrs" "len" (asks "AttributesImpl" "_attrs" "len") 0 ∧ Fixed 1 cdata (fixed cdata) ∧ Asks "AttributesImpl" "_attrs" "[]" (asks "AttributesImpl" "_attrs" "[]") 1 ∧
  Asks "AttributesImpl" "_attrs" "[]" (asks "AttributesImpl" "_attrs" "[]") 1 ∧ L1 (SameNameAt "AttributesImpl") (sameName "AttributesImpl") ∧ L1 (SameNameAt "AttributesImpl") (sameName "AttributesImpl") ∧
  L0 (ListedAt "AttributesImpl" "_attrs" "keys") (listed "AttributesImpl" "_attrs" "keys") ∧ L0 (ListedAt "AttributesImpl" "_attrs" "keys") (listed "AttributesImpl" "_attrs" "keys") ∧ Asks "AttributesImpl" "_attrs" "len" (asks "AttributesImpl" "_attrs" "len") 0 ∧
  Asks "AttributesImpl" "_attrs" "[]" (asks "AttributesImpl" "_attrs" "[]") 1 ∧ L0 (ListedAt "AttributesImpl" "_attrs" "keys") (listed "AttributesImpl" "_attrs" "keys") ∧ L1 (AmongAt "AttributesImpl") (among "AttributesImpl") ∧ GetLaw getAt ∧
  L0 CopyAt (copied "AttributesImpl" ["_attrs"]) ∧ L0 (ListedAt "AttributesImpl" "_attrs" "items") (listed "AttributesImpl" "_attrs" "items") ∧ L0 (ListedAt "AttributesImpl" "_attrs" "values") (listed "AttributesImpl" "_attrs" "values")
theorem attrsHere : AttrsHere := ⟨setsL, askss, fixed_law, askss, askss, fun _ _ _ => sameName_iff.2 rfl, fun _ _ _ => sameName_iff.2 rfl, fun _ _ => listed_iff.2 rfl, fun _ _ => listed_iff.2 rfl, askss, askss, fun _ _ => listed_iff.2 rfl, fun _ _ _ => among_iff.2 rfl,
  fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact asks_iff.2 rfl, fun _ _ => copy_iff.2 rfl, fun _ _ => listed_iff.2 rfl, fun _ _ => listed_iff.2 rfl⟩
/-- In the order of the file: the six of AttributesNSImpl -/
def NSHere : Prop := NSInitLaw nsInit ∧ Each1 ValueByQAt valueByQ ∧ Each1 NameByQAt nameByQ ∧ Asks "AttributesNSImpl" "_qnames" "[]" (asks "AttributesNSImpl" "_qnames" "[]") 1 ∧ L0 (ListedAt "AttributesNSImpl" "_qnames" "values") (listed "AttributesNSImpl" "_qnames" "values") ∧ L0 CopyNSAt (copied "AttributesNSImpl" ["_attrs", "_qnames"])
theorem nsHere : NSHere := ⟨fun _ _ _ _ => rfl, ⟨fun _ _ _ _ => valueByQ_iff.2 rfl, fun v => findQ_settled v _⟩, ⟨fun _ _ _ _ => nameByQ_iff.2 rfl, fun v => findQ_settled v _⟩, askss, fun _ _ => listed_iff.2 rfl, fun _ _ => copyNS_iff.2 rfl⟩
/-! ### The laws of XMLFilterBase -/
/-- XMLFilterBase(parent=None) -/
def FilterInitLaw (p : O → M V) : Prop := ∀ a a', Arg a V.none a' → L0 (FilterInitAt a') (p a)
def filterInitA (a : O) : M V := filterInit (dflt a .none)
/-- In the order of the file: __init__, the three of an ErrorHandler, the thirteen of a ContentHandler, the two of a DTDHandler, resolveEntity, parse, setLocale, the four for features and properties, getParent, setParent -/
def FilterHere : Prop := FilterInitLaw filterInitA ∧
  Passes "XMLFilterBase" "_err_handler" "error" 1 (pass "XMLFilterBase" "_err_handler" "error") ∧
  Passes "XMLFilterBase" "_err_handler" "fatalError" 1 (pass "XMLFilterBase" "_err_handler" "fatalError") ∧
  Passes "XMLFilterBase" "_err_handler" "warning" 1 (pass "XMLFilterBase" "_err_handler" "warning") ∧
  Passes "XMLFilterBase" "_cont_handler" "setDocumentLocator" 1 (pass "XMLFilterBase" "_cont_handler" "setDocumentLocator") ∧
  Passes "XMLFilterBase" "_cont_handler" "startDocument" 0 (pass "XMLFilterBase" "_cont_handler" "startDocument") ∧
  Passes "XMLFilterBase" "_cont_handler" "endDocument" 0 (pass "XMLFilterBase" "_cont_handler" "endDocument") ∧
  Passes "XMLFilterBase" "_cont_handler" "startPrefixMapping" 2 (pass "XMLFilterBase" "_cont_handler" "startPrefixMapping") ∧
  Passes "XMLFilterBase" "_cont_handler" "endPrefixMapping" 1 (pass "XMLFilterBase" "_cont_handler" "endPrefixMapping") ∧
  Passes "XMLFilterBase" "_cont_handler" "startElement" 2 (pass "XMLFilterBase" "_cont_handler" "startElement") ∧
  Passes "XMLFilterBase" "_cont_handler" "endElement" 1 (pass "XMLFilterBase" "_cont_handler" "endElement") ∧
  Passes "XMLFilterBase" "_cont_handler" "startElementNS" 3 (pass "XMLFilterBase" "_cont_handler" "startElementNS") ∧
  Passes "XMLFilterBase" "_cont_handler" "endElementNS" 2 (pass "XMLFilterBase" "_cont_handler" "endElementNS") ∧
  Passes "XMLFilterBase" "_cont_handler" "characters" 1 (pass "XMLFilterBase" "_cont_handler" "characters") ∧
  Passes "XMLFilterBase" "_cont_handler" "ignorableWhitespace" 1 (pass "XMLFilterBase" "_cont_handler" "ignorableWhitespace") ∧
  Passes "XMLFilterBase" "_cont_handler" "processingInstruction" 2 (pass "XMLFilterBase" "_cont_handler" "processingInstruction") ∧
  Passes "XMLFilterBase" "_cont_handler" "skippedEntity" 1 (pass "XMLFilterBase" "_cont_handler" "skippedEntity") ∧
  Passes "XMLFilterBase" "_dtd_handler" "notationDecl" 3 (pass "XMLFilterBase" "_dtd_handler" "notationDecl") ∧
  Passes "XMLFilterBase" "_dtd_handler" "unparsedEntityDecl" 4 (pass "XMLFilterBase" "_dtd_handler" "unparsedEntityDecl") ∧
  Gives "XMLFilterBase" "_ent_handler" "resolveEntity" 2 (give "XMLFilterBase" "_ent_handler" "resolveEntity") ∧
  L1 FilterParseAt filterParse ∧
  Passes "XMLFilterBase" "_parent" "setLocale" 1 (pass "XMLFilterBase" "_parent" "setLocale") ∧
  Gives "XMLFilterBase" "_parent" "getFeature" 1 (give "XMLFilterBase" "_parent" "getFeature") ∧
  Passes "XMLFilterBase" "_parent" "setFeature" 2 (pass "XMLFilterBase" "_parent" "setFeature") ∧
  Gives "XMLFilterBase" "_parent" "getProperty" 1 (give "XMLFilterBase" "_parent" "getProperty") ∧
  Passes "XMLFilterBase" "_parent" "setProperty" 2 (pass "XMLFilterBase" "_parent" "setProperty") ∧
  Gets "XMLFilterBase" "_parent" (field "XMLFilterBase" "_parent") ∧
  Sets "self._parent" (setsA "self._parent")
theorem filterHere : FilterHere := ⟨fun _ _ a _ _ => by rw [arg_iff.1 a]; exact filterInit_iff.2 rfl, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, passes, gives, fun _ _ _ => filterParse_iff.2 rfl, passes, gives, passes, gives, passes, gets, setsL⟩

/-! ### Wrong functions for the short bodies, for each row at once -/
def nones (k : Nat) : List V := List.replicate k .none
/-- Another constant, such as None for an error, 0 for -1 or an error with another text -/
theorem fix_wrong1 {k r r'} (h : r' ≠ r) : ¬Fixed k r (fixed r') := fun L => h (congrArg Prod.fst (L (nones k) (by simp [nones]) (tell []) e0))
/-- The first argument is looked at: a true one is given back. -/
theorem fix_wrong2 {k r} (h : r ≠ .ok (.int 1)) : ¬Fixed (k + 1) r (fun l => if (l.head?.map V.truth).getD false = true then (fun _ s => (.ok (l.headD .none), s)) else fixed r l) := fun L => h (congrArg Prod.fst (L (.int 1 :: nones k) (by simp [nones]) (tell []) e0)).symm
/-- An attribute is set. -/
theorem fix_wrong3 {k r} {n : String} {v : V} : ¬Fixed k r (fun l w s => fixed r l w (s.put [(cs n, v)])) := fun L => by
  have h := congrFun (congrArg (fun x => x.2.attrs) (L (nones k) (by simp [nones]) (tell []) e0)) (cs n)
  simp only [fixed, S.put, List.foldl, if_true] at h; exact absurd h (by simp [e0, have_])
/-- Something is asked, for instance print. -/
theorem fix_wrong4 {k r} {f : String} : ¬Fixed k r (fun l w s => fixed r l w (call f l [] w s).2) := fun L => by
  have h := congrArg (fun x => x.2.log.length) (L (nones k) (by simp [nones]) (tell []) e0)
  simp [fixed, call, World.call, e0, have_] at h
instance : DecidableEq (Except X V) := fun a b => match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse fun q => h (by cases q; rfl)
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse fun q => h (by cases q; rfl)
  | .ok _, .error _ => isFalse fun q => by cases q
  | .error _, .ok _ => isFalse fun q => by cases q
/-- The constants of the rows are not those of the wrong functions. -/
theorem fix_apart : (∀ t ∈ ["This method must be implemented!", "prepareParser must be overridden!"], missing t ≠ nothing ∧ missing t ≠ .ok (.int 1) ∧ missing t ≠ missing "This method must be implemented" ∧ missing t ≠ .error (builtinX "NotImplementedError" ["RuntimeError"])) ∧
  missing "This method must be implemented!" ≠ missing "prepareParser must be overridden!" ∧ noLocale ≠ nothing ∧ noLocale ≠ .ok (.int 1) ∧ noLocale ≠ .error (saxX "SAXNotRecognizedException" (cs "Locale support not implemented")) ∧ minusOne ≠ .ok (.int 0) ∧ minusOne ≠ nothing ∧ minusOne ≠ .ok (.int 1) ∧
  nothing ≠ minusOne ∧ nothing ≠ .ok (.int 1) ∧ nothing ≠ .ok (st "") ∧ cdata ≠ .ok (st "cdata") ∧ cdata ≠ nothing ∧ cdata ≠ .ok (.int 1) ∧ noItem ≠ nothing ∧ noItem ≠ .ok (.int 1) ∧ noItem ≠ .error (builtinX "TypeError" [] (cs "__getitem__")) := by decide +kernel
/-- The argument is given back. -/
theorem sets_wrong1 {n} : ¬Sets n (fun v => do let _ ← setsA n v; return v) := fun L => by have h := congrArg Prod.fst (L (.int 1) (tell []) e0); cases h
/-- A None is not kept. -/
theorem sets_wrong2 {n} : ¬Sets n (fun v => if v = .none then return .none else setsA n v) := fun L => by
  have h := congrFun (congrArg (fun x => x.2.attrs) (L .none (tell []) (e0.put [(cs n, .int 1)]))) (cs n)
  simp [S.put] at h; exact absurd h (by simp [pure, e0, have_])
/-- Another attribute is set. -/
theorem sets_wrong3 {n m : String} (h : cs m ≠ cs n) : ¬Sets n (setsA m) := fun L => by
  have q := congrFun (congrArg (fun x => x.2.attrs) (L .none (tell []) e0)) (cs n)
  simp [setsA, keep, puts, S.put, bind, Then, pure, Ne.symm h, e0, have_] at q
/-- Nothing is kept. -/
theorem sets_wrong4 {n} : ¬Sets n (fun _ => return .none) := fun L => by
  have h := congrFun (congrArg (fun x => x.2.attrs) (L .none (tell []) e0)) (cs n)
  simp [S.put, pure, e0, have_] at h
def getRows : List (String × String) := [("SAXException", "_msg"), ("SAXException", "_exception"), ("SAXParseException", "_colnum"), ("SAXParseException", "_linenum"), ("SAXParseException", "_systemId"), ("XMLReader", "_cont_handler"), ("XMLReader", "_dtd_handler"), ("XMLReader", "_ent_handler"), ("XMLReader", "_err_handler"), ("InputSource", "_InputSource__public_id"), ("InputSource", "_InputSource__system_id"), ("InputSource", "_InputSource__encoding"), ("InputSource", "_InputSource__bytefile"), ("InputSource", "_InputSource__charfile"), ("XMLFilterBase", "_parent")]
theorem getsW {c n} {p : M V} {s} (d : look [] (p (tell []) s) ≠ look [] (field c n (tell []) s)) : ¬Gets c n p := no0 (At := FieldAt c n) (m := field c n) field_iff [] _ _ d
/-- None in the place of a missing attribute -/
theorem gets_wrong1 : ∀ x ∈ getRows, ¬Gets x.1 x.2 (tryX (field x.1 x.2) ["AttributeError"] fun _ => return .none) := fun x h => getsW (s := e0) ((by decide +kernel : ∀ x ∈ getRows, look [] (tryX (field x.1 x.2) ["AttributeError"] (fun _ => return .none) (tell []) e0) ≠ look [] (field x.1 x.2 (tell []) e0)) x h)
def held1 (n : String) : S := have_ [("self." ++ n, .int 1)]
/-- The text of what is there -/
theorem gets_wrong2 : ∀ x ∈ getRows, ¬Gets x.1 x.2 (do return .str (← strM (← field x.1 x.2))) := fun x h => getsW (s := held1 x.2) ((by decide +kernel : ∀ x ∈ getRows, look [] ((do return .str (← strM (← field x.1 x.2)) : M V) (tell []) (held1 x.2)) ≠ look [] (field x.1 x.2 (tell []) (held1 x.2))) x h)
/-- Another attribute of the same class -/
theorem gets_wrong3 : ∀ x ∈ getRows, ∀ z ∈ getRows, x.1 = z.1 → x.2 ≠ z.2 → ¬Gets x.1 x.2 (field z.1 z.2) := fun x h z g a b => getsW (s := held1 x.2) ((by decide +kernel : ∀ x ∈ getRows, ∀ z ∈ getRows, x.1 = z.1 → x.2 ≠ z.2 → look [] (field z.1 z.2 (tell []) (held1 x.2)) ≠ look [] (field x.1 x.2 (tell []) (held1 x.2))) x h z g a b)
/-- What is there is called. -/
theorem gets_wrong4 : ∀ x ∈ getRows, ¬Gets x.1 x.2 (do callK (← field x.1 x.2) [] []) := fun x h => getsW (s := held1 x.2) ((by decide +kernel : ∀ x ∈ getRows, look [] ((do callK (← field x.1 x.2) [] [] : M V) (tell []) (held1 x.2)) ≠ look [] (field x.1 x.2 (tell []) (held1 x.2))) x h)
def passRows : List (String × String × Nat) := [("_err_handler", "error", 1), ("_err_handler", "fatalError", 1), ("_err_handler", "warning", 1), ("_cont_handler", "setDocumentLocator", 1), ("_cont_handler", "startDocument", 0), ("_cont_handler", "endDocument", 0), ("_cont_handler", "startPrefixMapping", 2), ("_cont_handler", "endPrefixMapping", 1), ("_cont_handler", "startElement", 2), ("_cont_handler", "endElement", 1), ("_cont_handler", "startElementNS", 3), ("_cont_handler", "endElementNS", 2), ("_cont_handler", "characters", 1), ("_cont_handler", "ignorableWhitespace", 1), ("_cont_handler", "processingInstruction", 2), ("_cont_handler", "skippedEntity", 1), ("_dtd_handler", "notationDecl", 3), ("_dtd_handler", "unparsedEntityDecl", 4), ("_parent", "setLocale", 1), ("_parent", "setFeature", 2), ("_parent", "setProperty", 2)]
def giveRows : List (String × String × Nat) := [("_ent_handler", "resolveEntity", 2), ("_parent", "getFeature", 1), ("_parent", "getProperty", 1)]
def ints (k : Nat) : List V := (List.range k).map fun i => V.int (Int.ofNat i)
theorem ints_len {k} : (ints k).length = k := by simp [ints]
def onH (a : String) (v : V := .obj 1) : S := have_ [("self." ++ a, v)]
def fp (x : String × String × Nat) (l : List V) : M V := pass "XMLFilterBase" x.1 x.2.1 l
def fg (x : String × String × Nat) (l : List V) : M V := give "XMLFilterBase" x.1 x.2.1 l
theorem passW {x : String × String × Nat} {p : List V → M V} {v} (d : look [] (p (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v))) : ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 p := fun L => no0 (At := PassAt "XMLFilterBase" x.1 x.2.1 (ints x.2.2)) (m := fp x (ints x.2.2)) pass_iff [] _ _ d (L _ ints_len)
theorem giveW {x : String × String × Nat} {p : List V → M V} {v} (d : look [] (p (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v)) ≠ look [] (fg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 v))) : ¬Gives "XMLFilterBase" x.1 x.2.1 x.2.2 p := fun L => no0 (At := GiveAt "XMLFilterBase" x.1 x.2.1 (ints x.2.2)) (m := fg x (ints x.2.2)) give_iff [] _ _ d (L _ ints_len)
/-- The answer is given. -/
theorem pass_wrong1 : ∀ x ∈ passRows, ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 (fg x) := fun x h => passW (v := .obj 1) ((by decide +kernel : ∀ x ∈ passRows, look [] (fg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)
/-- Without a handler nothing happens. -/
theorem pass_wrong2 : ∀ x ∈ passRows, ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 (fun l => tryX (fp x l) ["AttributeError"] fun _ => return .none) := fun x h => passW (v := .none) ((by decide +kernel : ∀ x ∈ passRows, look [] (tryX (fp x (ints x.2.2)) ["AttributeError"] (fun _ => return .none) (tell [.ok (.int 7)]) (onH x.1 .none)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 .none))) x h)
/-- The last argument is dropped, or, where there is none, None is given. -/
theorem pass_wrong3 : ∀ x ∈ passRows, ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 (fun l => fp x (if l = [] then [.none] else l.dropLast)) := fun x h => passW (v := .obj 1) ((by decide +kernel : ∀ x ∈ passRows, look [] (fp x (if ints x.2.2 = [] then [.none] else (ints x.2.2).dropLast) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)
/-- The arguments in the other order, for the rows with more than one -/
theorem pass_wrong4 : ∀ x ∈ passRows, 1 < x.2.2 → ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 (fun l => fp x l.reverse) := fun x h g => passW (v := .obj 1) ((by decide +kernel : ∀ x ∈ passRows, 1 < x.2.2 → look [] (fp x (ints x.2.2).reverse (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h g)
/-- The method of another row is called. -/
theorem pass_wrong5 : ∀ x ∈ passRows, ∀ z ∈ passRows, x.2.1 ≠ z.2.1 → ¬Passes "XMLFilterBase" x.1 x.2.1 x.2.2 (fp (x.1, z.2)) := fun x h z g a => passW (v := .obj 1) ((by decide +kernel : ∀ x ∈ passRows, ∀ z ∈ passRows, x.2.1 ≠ z.2.1 → look [] (fp (x.1, z.2) (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h z g a)
/-- The answer is dropped. -/
theorem give_wrong1 : ∀ x ∈ giveRows, ¬Gives "XMLFilterBase" x.1 x.2.1 x.2.2 (fp x) := fun x h => giveW (v := .obj 1) ((by decide +kernel : ∀ x ∈ giveRows, look [] (fp x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)
/-- Without a handler the answer is None. -/
theorem give_wrong2 : ∀ x ∈ giveRows, ¬Gives "XMLFilterBase" x.1 x.2.1 x.2.2 (fun l => tryX (fg x l) ["AttributeError"] fun _ => return .none) := fun x h => giveW (v := .none) ((by decide +kernel : ∀ x ∈ giveRows, look [] (tryX (fg x (ints x.2.2)) ["AttributeError"] (fun _ => return .none) (tell [.ok (.int 7)]) (onH x.1 .none)) ≠ look [] (fg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1 .none))) x h)
/-- The last argument is dropped. -/
theorem give_wrong3 : ∀ x ∈ giveRows, ¬Gives "XMLFilterBase" x.1 x.2.1 x.2.2 (fun l => fg x l.dropLast) := fun x h => giveW (v := .obj 1) ((by decide +kernel : ∀ x ∈ giveRows, look [] (fg x (ints x.2.2).dropLast (tell [.ok (.int 7)]) (onH x.1)) ≠ look [] (fg x (ints x.2.2) (tell [.ok (.int 7)]) (onH x.1))) x h)

/-! ### handler.py -/
def boomS : S := have_ [("raised by 7", V.list [V.list [st "SAXParseException", st "SAXException", st "Exception"], st "m"])]
theorem raise_wrong {p : V → M V} (e) (d : look [] (p e (tell []) boomS) ≠ look [] (raiseIt e (tell []) boomS)) : ¬L1 RaiseAt p := no1 raiseIt_iff e [] _ _ d
/-- The error is given back. -/
theorem raise_wrong1 : ¬L1 RaiseAt (fun e => return e) := raise_wrong (.obj 7) (by decide +kernel)
/-- It is printed, as a warning is. -/
theorem raise_wrong2 : ¬L1 RaiseAt warn := raise_wrong (.obj 7) (by decide +kernel)
/-- It is wrapped in a SAXException. -/
theorem raise_wrong3 : ¬L1 RaiseAt (fun e => tryX (raiseIt e) ["Exception"] fun x => raise (saxX "SAXException" x.text)) := raise_wrong (.obj 7) (by decide +kernel)
/-- None raises nothing. -/
theorem raise_wrong4 : ¬L1 RaiseAt (fun e => if e = .none then return .none else raiseIt e) := raise_wrong .none (by decide +kernel)
theorem warn_wrong {p : V → M V} (l) (d : look [] (p (.obj 7) (tell l) boomS) ≠ look [] (warn (.obj 7) (tell l) boomS)) : ¬L1 WarnAt p := no1 warn_iff (.obj 7) [] _ _ d
theorem warn_wrong1 : ¬L1 WarnAt raiseIt := warn_wrong [] (by decide +kernel)
/-- An error of print is passed over. -/
theorem warn_wrong2 : ¬L1 WarnAt (fun e => tryX (warn e) ["ValueError"] fun _ => return .none) := warn_wrong [boom] (by decide +kernel)
/-- The text is printed. -/
theorem warn_wrong3 : ¬L1 WarnAt (fun e => do warn (← call "str" [e])) := warn_wrong [] (by decide +kernel)
/-- What print gives is given. -/
theorem warn_wrong4 : ¬L1 WarnAt (fun e => call "print" [e]) := warn_wrong [.ok (.int 1)] (by decide +kernel)
theorem loc_wrong {p : M V} (s) (d : look ["self._locator"] (p (tell []) s) ≠ look ["self._locator"] (locatorInit (tell []) s)) : ¬LocatorInitLaw p := fun L => d (by rw [L]; rfl)
/-- Nothing is set, so that a look at it is an AttributeError. -/
theorem loc_wrong1 : ¬LocatorInitLaw (return .none) := loc_wrong e0 (by decide +kernel)
/-- A locator that is there stays. -/
theorem loc_wrong2 : ¬LocatorInitLaw (fun w s => if (s.attrs (cs "self._locator")).isSome = true then (.ok .none, s) else locatorInit w s) := loc_wrong (have_ [("self._locator", .obj 1)]) (by decide +kernel)
theorem loc_wrong3 : ¬LocatorInitLaw (setsA "self._locator" (.bool false)) := loc_wrong e0 (by decide +kernel)
theorem res_wrong {p : V → V → M V} (a b) (d : look [] (p a b (tell []) e0) ≠ look [] (resolve a b (tell []) e0)) : ¬ResolveLaw p := fun L => d (by rw [L]; rfl)
/-- The public id is given. -/
theorem res_wrong1 : ¬ResolveLaw (fun a _ => return a) := res_wrong (st "p") (st "s") (by decide +kernel)
/-- A false system id gives the public one. -/
theorem res_wrong2 : ¬ResolveLaw (fun a b => ifV b (return b) (return a)) := res_wrong (st "p") (st "") (by decide +kernel)
/-- The answer is an InputSource. -/
theorem res_wrong3 : ¬ResolveLaw (fun _ b => call "InputSource" [b]) := res_wrong (st "p") (st "s") (by decide +kernel)
def mod_ : V → M V := moduleAttr "xml.sax.handler" "2.0beta"
theorem mod_wrong {p : V → M V} (n l) (d : look [] (p n (tell l) e0) ≠ look [] (mod_ n (tell l) e0)) : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") p := no1 moduleAttr_iff n [] _ _ d
/-- The version of expatreader -/
theorem mod_wrong1 : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (moduleAttr "xml.sax.handler" "0.20") := mod_wrong (st "version") [] (by decide +kernel)
/-- There is no warning. -/
theorem mod_wrong2 : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (without "_deprecated" ∘ mod_) := mod_wrong (st "version") [] (by decide +kernel)
/-- Another name gives None. -/
theorem mod_wrong3 : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (fun n => tryX (mod_ n) ["AttributeError"] fun _ => return .none) := mod_wrong (st "x") [] (by decide +kernel)
/-- A warning that is made an error is passed over. -/
theorem mod_wrong4 : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (fun n => tryX (mod_ n) ["DeprecationWarning"] fun _ => return st "2.0beta") := mod_wrong (st "version") [.error (builtinX "DeprecationWarning" ["Warning"])] (by decide +kernel)
/-- It is to go with 3.21. -/
theorem mod_wrong5 : ¬L1 (ModuleAttrAt "xml.sax.handler" "2.0beta") (relog "_deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 21])] }) ∘ mod_) := mod_wrong (st "version") [] (by decide +kernel)

/-! ### _exceptions.py -/
def attrsE : List String := ["self._msg", "self._exception", "self.args", "self._locator", "self._systemId", "self._colnum", "self._linenum"]
theorem sex_wrong {p : V → O → M V} (e) (d : look attrsE (p (st "m") e (tell []) e0) ≠ look attrsE (saxInitA (st "m") e (tell []) e0)) : ¬SaxInitLaw p := fun L => d (by rw [L _ _ _ (arg_iff.2 rfl)]; rfl)
/-- The exception is dropped. -/
theorem sex_wrong1 : ¬SaxInitLaw (fun m _ => saxInitA m none) := sex_wrong (some (.obj 1)) (by decide +kernel)
/-- args has the exception too. -/
theorem sex_wrong2 : ¬SaxInitLaw (fun m e => do let _ ← saxInitA m e; keep [("self.args", Dt.tupleV [m, dflt e .none])]) := sex_wrong none (by decide +kernel)
/-- Without an exception there is no attribute for it. -/
theorem sex_wrong3 : ¬SaxInitLaw (fun m e => match e with | some e => saxInitA m (some e) | none => keep [("self._msg", m), ("self.args", Dt.tupleV [m])]) := sex_wrong none (by decide +kernel)
theorem par_wrong {p : V → V → V → M V} (l) (d : look attrsE (p (st "m") (.obj 1) (.obj 2) (tell l) e0) ≠ look attrsE (parseInit (st "m") (.obj 1) (.obj 2) (tell l) e0)) : ¬ParseInitLaw p := fun L => no0 (At := ParseInitAt (st "m") (.obj 1) (.obj 2)) (m := parseInit (st "m") (.obj 1) (.obj 2)) parseInit_iff attrsE _ _ d (L _ _ _)
def three : List A := [.ok (st "s"), .ok (.int 5), .ok (.int 7)]
/-- Column and line change places. -/
theorem par_wrong1 : ¬ParseInitLaw (fun m e l => do let _ ← parseInit m e l; keep [("self._colnum", .int 7), ("self._linenum", .int 5)]) := par_wrong three (by decide +kernel)
/-- The locator is asked only when it is needed. -/
theorem par_wrong2 : ¬ParseInitLaw (fun m e l => do let _ ← saxInit m e; keep [("self._locator", l)]) := par_wrong three (by decide +kernel)
/-- An error of the locator is passed over. -/
theorem par_wrong3 : ¬ParseInitLaw (fun m e l => tryX (parseInit m e l) ["ValueError"] fun _ => return .none) := par_wrong [boom] (by decide +kernel)
/-- The exception is dropped. -/
theorem par_wrong4 : ¬ParseInitLaw (fun m _ l => parseInit m .none l) := par_wrong three (by decide +kernel)
/-- The public id is asked too. -/
theorem par_wrong5 : ¬ParseInitLaw (fun m e l => do let _ ← parseInit m e l; Sv.quiet (call "getPublicId" [l])) := par_wrong three (by decide +kernel)
theorem pst_wrong {p : M V} (l) (d : look [] (p (tell l) (have_ [("self._msg", st "m")])) ≠ look [] (parseStr (tell l) (have_ [("self._msg", st "m")]))) : ¬L0 ParseStrAt p := no0 parseStr_iff [] _ _ d
/-- A None is told as None. -/
theorem pst_wrong1 : ¬L0 ParseStrAt (do let a ← call "self.getSystemId"; let b ← call "self.getLineNumber"; let c ← call "self.getColumnNumber"; let m ← ownA "self._msg" "SAXParseException"; return .str ((← strN a) ++ (58 :: ((← strN b) ++ (58 :: ((← strN c) ++ (cs ": " ++ (← strN m)))))))) := pst_wrong [] (by decide +kernel)
/-- The column stands before the line. -/
theorem pst_wrong2 : ¬L0 ParseStrAt (do let a ← orElse "self.getSystemId" (st "<unknown>"); let b ← orElse "self.getColumnNumber" (st "?"); let c ← orElse "self.getLineNumber" (st "?"); let m ← ownA "self._msg" "SAXParseException"; return .str ((← strN a) ++ (58 :: ((← strN b) ++ (58 :: ((← strN c) ++ (cs ": " ++ (← strN m)))))))) := pst_wrong three (by decide +kernel)
/-- The message is given alone, as by a SAXException. -/
theorem pst_wrong3 : ¬L0 ParseStrAt (field "SAXParseException" "_msg") := pst_wrong three (by decide +kernel)
/-- The four values are looked up first, as the text of the source has it. -/
theorem pst_wrong5 : ¬L0 ParseStrAt (do let _ ← ownA "self._msg" "SAXParseException"; parseStr) :=
  no0 (p := do let _ ← ownA "self._msg" "SAXParseException"; parseStr) parseStr_iff [] (tell [ob 1]) e0 (by decide +kernel)
/-- The line 0 is unknown. -/
theorem pst_wrong4 : ¬L0 ParseStrAt (do let r ← parseStr; if r = st "s:0:7: m" then return st "s:?:7: m" else return r) := pst_wrong [.ok (st "s"), .ok (.int 0), .ok (.int 7)] (by decide +kernel)
theorem pub_wrong {p : List V → M V} (v l) (d : look [] (p [] (tell l) (have_ [("self._locator", v)])) ≠ look [] (give "SAXParseException" "_locator" "getPublicId" [] (tell l) (have_ [("self._locator", v)]))) : ¬Gives "SAXParseException" "_locator" "getPublicId" 0 p := fun L => no0 (At := GiveAt "SAXParseException" "_locator" "getPublicId" []) (m := give "SAXParseException" "_locator" "getPublicId" []) give_iff [] _ _ d (L [] rfl)
/-- The system id is asked. -/
theorem pub_wrong1 : ¬Gives "SAXParseException" "_locator" "getPublicId" 0 (give "SAXParseException" "_locator" "getSystemId") := pub_wrong (.obj 1) [] (by decide +kernel)
/-- An error of the locator gives None. -/
theorem pub_wrong2 : ¬Gives "SAXParseException" "_locator" "getPublicId" 0 (fun l => tryX (give "SAXParseException" "_locator" "getPublicId" l) ["ValueError"] fun _ => return .none) := pub_wrong (.obj 1) [boom] (by decide +kernel)
/-- None is given always. -/
theorem pub_wrong3 : ¬Gives "SAXParseException" "_locator" "getPublicId" 0 (fun _ => return .none) := pub_wrong (.obj 1) [.ok (st "p")] (by decide +kernel)

/-! ### XMLReader, IncrementalParser, _test -/
def attrsR : List String := ["self._cont_handler", "self._dtd_handler", "self._ent_handler", "self._err_handler", "self._bufsize", "self._parent"]
def four : List A := [ob 1, ob 2, ob 3, ob 4]
theorem rdi_wrong {p : M V} (l) (d : look attrsR (p (tell l) e0) ≠ look attrsR (readerInit (tell l) e0)) : ¬L0 ReaderInitAt p := no0 readerInit_iff attrsR _ _ d
/-- There are no handlers yet. -/
theorem rdi_wrong1 : ¬L0 ReaderInitAt (keep [("self._cont_handler", .none), ("self._dtd_handler", .none), ("self._ent_handler", .none), ("self._err_handler", .none)]) := rdi_wrong four (by decide +kernel)
/-- Two of them change places. -/
theorem rdi_wrong2 : ¬L0 ReaderInitAt (do let _ ← readerInit; keep [("self._dtd_handler", .obj 3), ("self._ent_handler", .obj 2)]) := rdi_wrong four (by decide +kernel)
/-- The error handler is dropped. -/
theorem rdi_wrong3 : ¬L0 ReaderInitAt (without "handler.ErrorHandler" readerInit) := rdi_wrong four (by decide +kernel)
/-- An error of the third is passed over. -/
theorem rdi_wrong4 : ¬L0 ReaderInitAt (tryX readerInit ["ValueError"] fun _ => return .none) := rdi_wrong [ob 1, ob 2, boom] (by decide +kernel)
def unkRows : List (String × Nat) := [("Feature", 0), ("Feature", 1), ("Property", 0), ("Property", 1)]
theorem unkW {x : String × Nat} {p : V → List V → M V} (n l) (d : look [] (p n (ints x.2) (tell l) e0) ≠ look [] (unknown x.1 n (tell l) e0)) : ¬Unknown x.1 x.2 p := fun L => no0 (At := UnknownAt x.1 n) (m := unknown x.1 n) unknown_iff [] _ _ d (L n _ ints_len)
/-- An unknown name gives None. -/
theorem unk_wrong1 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun _ _ => return .none) := fun x h => unkW (st "a") [] ((by decide +kernel : ∀ x ∈ unkRows, look [] ((return .none : M V) (tell []) e0) ≠ look [] (unknown x.1 (st "a") (tell []) e0)) x h)
/-- The name is told by its repr. -/
theorem unk_wrong2 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun n _ => do raise (unknownX x.1 (← Dt.pctOne (reprN 9) n))) := fun x h => unkW (st "a") [] ((by decide +kernel : ∀ x ∈ unkRows, look [] ((do raise (unknownX x.1 (← Dt.pctOne (reprN 9) (st "a"))) : M V) (tell []) e0) ≠ look [] (unknown x.1 (st "a") (tell []) e0)) x h)
/-- The words of the other kind -/
theorem unk_wrong3 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun n _ => unknown (if x.1 = "Feature" then "Property" else "Feature") n) := fun x h => unkW (st "a") [] ((by decide +kernel : ∀ x ∈ unkRows, look [] (unknown (if x.1 = "Feature" then "Property" else "Feature") (st "a") (tell []) e0) ≠ look [] (unknown x.1 (st "a") (tell []) e0)) x h)
/-- It is a SAXNotSupportedException. -/
theorem unk_wrong4 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun n _ => tryX (unknown x.1 n) ["SAXNotRecognizedException"] fun e => raise (saxX "SAXNotSupportedException" e.text)) := fun x h => unkW (st "a") [] ((by decide +kernel : ∀ x ∈ unkRows, look [] (tryX (unknown x.1 (st "a")) ["SAXNotRecognizedException"] (fun e => raise (saxX "SAXNotSupportedException" e.text)) (tell []) e0) ≠ look [] (unknown x.1 (st "a") (tell []) e0)) x h)
/-- A tuple is told as a tuple is. -/
theorem unk_wrong5 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun n _ => do raise (unknownX x.1 (← strN n))) := fun x h => unkW (Dt.tupleV [st "a"]) [] ((by decide +kernel : ∀ x ∈ unkRows, look [] ((do raise (unknownX x.1 (← strN (Dt.tupleV [st "a"]))) : M V) (tell []) e0) ≠ look [] (unknown x.1 (Dt.tupleV [st "a"]) (tell []) e0)) x h)
theorem bui_wrong {p : O → M V} (b l) (d : look attrsR (p b (tell l) e0) ≠ look attrsR (incrInitA b (tell l) e0)) : ¬IncrInitLaw p := fun L => no0 (At := IncrInitAt (dflt b (.int 65536))) (m := incrInitA b) incrInit_iff attrsR _ _ d (L b _ (arg_iff.2 rfl))
/-- The size is that of the expat reader when it is left out. -/
theorem bui_wrong1 : ¬IncrInitLaw (fun b => incrInitA (some (dflt b (.int 65516)))) := bui_wrong none four (by decide +kernel)
/-- The size is dropped. -/
theorem bui_wrong2 : ¬IncrInitLaw (fun _ => incrInitA none) := bui_wrong (some (.int 1)) four (by decide +kernel)
/-- XMLReader.__init__ is left out. -/
theorem bui_wrong3 : ¬IncrInitLaw (fun b => setsA "self._bufsize" (dflt b (.int 65536))) := bui_wrong none four (by decide +kernel)
/-- The size is kept only behind the handlers, so that it is missing after an error. -/
theorem bui_wrong4 : ¬IncrInitLaw (fun b => do let _ ← readerInit; setsA "self._bufsize" (dflt b (.int 65536))) := bui_wrong none [boom] (by decide +kernel)
def ip : Nat → V → M V := incrParse "IncrementalParser"
theorem ipa_wrong {p : Nat → V → M V} (l) (d : look attrsR (p 3 (.obj 9) (tell l) (have_ [("self._bufsize", .int 4)])) ≠ look attrsR (ip 3 (.obj 9) (tell l) (have_ [("self._bufsize", .int 4)]))) : ¬Each1 (IncrParseAt "IncrementalParser") p := fun L => no1 (At := IncrParseAt "IncrementalParser" 3) incrParse_iff (.obj 9) attrsR _ _ d (L.1 3)
/-- The source, prepareParser, the character stream, and then read, one piece, feed, read, nothing -/
def streamA : List A := [ob 1, okN, ob 2, ob 3, .ok (bk "ab"), okN, ob 3, .ok (bk "")]
/-- The source is not prepared. -/
theorem ipa_wrong1 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => without "saxutils.prepare_input_source" (ip n v)) := ipa_wrong streamA (by decide +kernel)
/-- Only the first piece is read. -/
theorem ipa_wrong2 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => tryX (ip (min n 1) v) ["RuntimeError"] fun _ => call "self.close") := ipa_wrong streamA (by decide +kernel)
/-- The byte stream is asked first. -/
theorem ipa_wrong3 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => relog "getCharacterStream" (fun c => { c with fn := cs "getByteStream" }) (ip n v)) := ipa_wrong streamA (by decide +kernel)
/-- There is no close at the end. -/
theorem ipa_wrong4 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => without "self.close" (ip n v)) := ipa_wrong streamA (by decide +kernel)
/-- After an error the parser is closed too. -/
theorem ipa_wrong5 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => tryX (ip n v) ["ValueError"] fun e => do let _ ← call "self.close"; raise e) := ipa_wrong [ob 1, boom] (by decide +kernel)
/-- Pieces of 65536 are read, whatever the size is. -/
theorem ipa_wrong6 : ¬Each1 (IncrParseAt "IncrementalParser") (fun n v => seen "self._bufsize" (.int 65536) (ip n v)) := ipa_wrong streamA (by decide +kernel)
theorem tes_wrong {p : M V} (l) (d : look [] (p (tell l) e0) ≠ look [] (testAll (tell l) e0)) : ¬L0 TestAt p := no0 testAll_iff [] _ _ d
/-- The Locator is given back. -/
theorem tes_wrong1 : ¬L0 TestAt (do let _ ← call "XMLReader"; let _ ← call "IncrementalParser"; call "Locator") := tes_wrong [ob 1, ob 2, ob 3] (by decide +kernel)
theorem tes_wrong2 : ¬L0 TestAt (without "Locator" testAll) := tes_wrong [] (by decide +kernel)
/-- An error is passed over. -/
theorem tes_wrong3 : ¬L0 TestAt (tryX testAll ["ValueError"] fun _ => return .none) := tes_wrong [boom] (by decide +kernel)

/-! ### InputSource -/
def attrsI : List String := ["public_id", "system_id", "encoding", "bytefile", "charfile"].map ("self._InputSource__" ++ ·)
theorem src_wrong {p : O → M V} (a s) (d : look attrsI (p a (tell []) s) ≠ look attrsI (sourceA a (tell []) s)) : ¬SourceLaw p := fun L => d (by rw [L _ _ (arg_iff.2 rfl)]; rfl)
/-- The argument is the public id. -/
theorem src_wrong1 : ¬SourceLaw (fun a => do let _ ← sourceA none; setsA "self._InputSource__public_id" (dflt a .none)) := src_wrong (some (st "s")) e0 (by decide +kernel)
/-- The system id is '' when it is left out. -/
theorem src_wrong2 : ¬SourceLaw (fun a => sourceA (some (dflt a (st "")))) := src_wrong none e0 (by decide +kernel)
/-- A second __init__ leaves the streams. -/
theorem src_wrong3 : ¬SourceLaw (fun a => keep ((sourceMade (dflt a .none)).take 3)) := src_wrong none (have_ [("self._InputSource__bytefile", .obj 1)]) (by decide +kernel)

/-! ### AttributesImpl and AttributesNSImpl -/
def onA (a q : V := .obj 1) : S := have_ [("self._attrs", a), ("self._qnames", q)]
/-- The rows that are one question to a mapping: the class, the mapping, the question and the number of the arguments -/
def askRows : List (String × String × String × Nat) := [("AttributesImpl", "_attrs", "len", 0), ("AttributesImpl", "_attrs", "[]", 1), ("AttributesNSImpl", "_qnames", "[]", 1)]
def aq (x : String × String × String × Nat) (l : List V) : M V := asks x.1 x.2.1 x.2.2.1 l
theorem askW {x : String × String × String × Nat} {p : List V → M V} {s l} (d : look [] (p (ints x.2.2.2) (tell l) s) ≠ look [] (aq x (ints x.2.2.2) (tell l) s)) : ¬Asks x.1 x.2.1 x.2.2.1 p x.2.2.2 := fun L => no0 (At := AsksAt x.1 x.2.1 x.2.2.1 (ints x.2.2.2)) (m := aq x (ints x.2.2.2)) asks_iff [] _ _ d (L _ ints_len)
def onQ : S := onA (.obj 1) (.obj 2)
def noKeyA : A := .error (builtinX "KeyError" ["LookupError"])
/-- An error, such as a KeyError, gives None. -/
theorem ask_wrong1 : ∀ x ∈ askRows, ¬Asks x.1 x.2.1 x.2.2.1 (fun l => tryX (aq x l) ["KeyError"] fun _ => return .none) x.2.2.2 := fun x h => askW ((by decide +kernel : ∀ x ∈ askRows, look [] (tryX (aq x (ints x.2.2.2)) ["KeyError"] (fun _ => return .none) (tell [noKeyA]) onQ) ≠ look [] (aq x (ints x.2.2.2) (tell [noKeyA]) onQ)) x h)
/-- The other mapping is asked. -/
theorem ask_wrong2 : ∀ x ∈ askRows, ¬Asks x.1 x.2.1 x.2.2.1 (asks x.1 (if x.2.1 = "_attrs" then "_qnames" else "_attrs") x.2.2.1) x.2.2.2 := fun x h => askW ((by decide +kernel : ∀ x ∈ askRows, look [] (asks x.1 (if x.2.1 = "_attrs" then "_qnames" else "_attrs") x.2.2.1 (ints x.2.2.2) (tell []) onQ) ≠ look [] (aq x (ints x.2.2.2) (tell []) onQ)) x h)
/-- A true answer is given as True. -/
theorem ask_wrong3 : ∀ x ∈ askRows, ¬Asks x.1 x.2.1 x.2.2.1 (fun l => do ifV (← aq x l) (return .bool true) (return .bool false)) x.2.2.2 := fun x h => askW ((by decide +kernel : ∀ x ∈ askRows, look [] ((do ifV (← aq x (ints x.2.2.2)) (return .bool true) (return .bool false) : M V) (tell [.ok (st "v")]) onQ) ≠ look [] (aq x (ints x.2.2.2) (tell [.ok (st "v")]) onQ)) x h)
/-- The rows that are a list of what a mapping gives -/
def listRows : List (String × String × String) := [("AttributesImpl", "_attrs", "keys"), ("AttributesImpl", "_attrs", "items"), ("AttributesImpl", "_attrs", "values"), ("AttributesNSImpl", "_qnames", "values")]
def lq (x : String × String × String) : M V := listed x.1 x.2.1 x.2.2
theorem listW {x : String × String × String} {p : M V} {s l} (d : look [] (p (tell l) s) ≠ look [] (lq x (tell l) s)) : ¬L0 (ListedAt x.1 x.2.1 x.2.2) p := no0 (At := ListedAt x.1 x.2.1 x.2.2) (m := lq x) listed_iff [] _ _ d
/-- What the mapping gives is not made a list. -/
theorem list_wrong1 : ∀ x ∈ listRows, ¬L0 (ListedAt x.1 x.2.1 x.2.2) (asks x.1 x.2.1 x.2.2 []) := fun x h => listW ((by decide +kernel : ∀ x ∈ listRows, look [] (asks x.1 x.2.1 x.2.2 [] (tell []) onQ) ≠ look [] (lq x (tell []) onQ)) x h)
/-- The question of another row -/
theorem list_wrong2 : ∀ x ∈ listRows, ∀ z ∈ listRows, x.2.2 ≠ z.2.2 → ¬L0 (ListedAt x.1 x.2.1 x.2.2) (listed x.1 x.2.1 z.2.2) := fun x h z g a => listW ((by decide +kernel : ∀ x ∈ listRows, ∀ z ∈ listRows, x.2.2 ≠ z.2.2 → look [] (listed x.1 x.2.1 z.2.2 (tell []) onQ) ≠ look [] (lq x (tell []) onQ)) x h z g a)
/-- An error gives an empty list. -/
theorem list_wrong3 : ∀ x ∈ listRows, ¬L0 (ListedAt x.1 x.2.1 x.2.2) (tryX (lq x) ["ValueError"] fun _ => return .nil) := fun x h => listW ((by decide +kernel : ∀ x ∈ listRows, look [] (tryX (lq x) ["ValueError"] (fun _ => return .nil) (tell [boom]) onQ) ≠ look [] (lq x (tell [boom]) onQ)) x h)
/-- The list is sorted. -/
theorem list_wrong4 : ∀ x ∈ listRows, ¬L0 (ListedAt x.1 x.2.1 x.2.2) (relog "list" (fun c => { c with fn := cs "sorted" }) (lq x)) := fun x h => listW ((by decide +kernel : ∀ x ∈ listRows, look [] (relog "list" (fun c => { c with fn := cs "sorted" }) (lq x) (tell []) onQ) ≠ look [] (lq x (tell []) onQ)) x h)
theorem sna_wrong {p : V → M V} (l) (d : look ["the missing key"] (p (st "a") (tell l) onQ) ≠ look ["the missing key"] (sameName "AttributesImpl" (st "a") (tell l) onQ)) : ¬L1 (SameNameAt "AttributesImpl") p := no1 sameName_iff (st "a") ["the missing key"] _ _ d
/-- A name that is not there is given too. -/
theorem sna_wrong1 : ¬L1 (SameNameAt "AttributesImpl") (fun n => return n) := sna_wrong [no_] (by decide +kernel)
/-- None for a name that is not there -/
theorem sna_wrong2 : ¬L1 (SameNameAt "AttributesImpl") (fun n => tryX (sameName "AttributesImpl" n) ["KeyError"] fun _ => return .none) := sna_wrong [no_] (by decide +kernel)
/-- The value is given. -/
theorem sna_wrong3 : ¬L1 (SameNameAt "AttributesImpl") (fun n => asks "AttributesImpl" "_attrs" "[]" [n]) := sna_wrong [yes_] (by decide +kernel)
/-- The KeyError has no name. -/
theorem sna_wrong4 : ¬L1 (SameNameAt "AttributesImpl") (fun n => tryX (sameName "AttributesImpl" n) ["KeyError"] fun _ => noKey .none) := sna_wrong [no_] (by decide +kernel)
theorem amo_wrong {p : V → M V} (l) (d : look [] (p (st "a") (tell l) onQ) ≠ look [] (among "AttributesImpl" (st "a") (tell l) onQ)) : ¬L1 (AmongAt "AttributesImpl") p := no1 among_iff (st "a") [] _ _ d
/-- The names of the other mapping -/
theorem amo_wrong1 : ¬L1 (AmongAt "AttributesImpl") (fun n => do call "in" [n, ← ownA "self._qnames" "AttributesImpl"]) := amo_wrong [] (by decide +kernel)
/-- The values are looked through. -/
theorem amo_wrong2 : ¬L1 (AmongAt "AttributesImpl") (fun n => do call "in" [n, ← asks "AttributesImpl" "_attrs" "values" []]) := amo_wrong [] (by decide +kernel)
/-- An error is a no. -/
theorem amo_wrong3 : ¬L1 (AmongAt "AttributesImpl") (fun n => tryX (among "AttributesImpl" n) ["ValueError"] fun _ => return .bool false) := amo_wrong [boom] (by decide +kernel)
theorem gat_wrong {p : V → O → M V} (o l) (d : look [] (p (st "a") o (tell l) onQ) ≠ look [] (getAt (st "a") o (tell l) onQ)) : ¬GetLaw p := fun L => no0 (At := AsksAt "AttributesImpl" "_attrs" "get" [st "a", dflt o .none]) (m := getAt (st "a") o) asks_iff [] _ _ d (L _ o _ (arg_iff.2 rfl))
/-- The alternative is dropped. -/
theorem gat_wrong1 : ¬GetLaw (fun n _ => getAt n none) := gat_wrong (some (.int 1)) [] (by decide +kernel)
/-- '' when the alternative is left out -/
theorem gat_wrong2 : ¬GetLaw (fun n a => getAt n (some (dflt a (st "")))) := gat_wrong none [] (by decide +kernel)
/-- A missing name is a KeyError. -/
theorem gat_wrong3 : ¬GetLaw (fun n _ => asks "AttributesImpl" "_attrs" "[]" [n]) := gat_wrong none [] (by decide +kernel)
theorem cop_wrong {p : M V} (d : look [] (p (tell [ob 5]) onQ) ≠ look [] (copied "AttributesImpl" ["_attrs"] (tell [ob 5]) onQ)) : ¬L0 CopyAt p := no0 copy_iff [] _ _ d
/-- The same object is given. -/
theorem cop_wrong1 : ¬L0 CopyAt (return cls "self") := cop_wrong (by decide +kernel)
/-- The mapping is copied too. -/
theorem cop_wrong2 : ¬L0 CopyAt (do call "self.__class__" [← asks "AttributesImpl" "_attrs" "copy" []]) := cop_wrong (by decide +kernel)
/-- An AttributesImpl is made, whatever the class of self is. -/
theorem cop_wrong3 : ¬L0 CopyAt (relog "self.__class__" (fun c => { c with fn := cs "AttributesImpl" }) (copied "AttributesImpl" ["_attrs"])) := cop_wrong (by decide +kernel)
theorem cns_wrong {p : M V} (d : look [] (p (tell [ob 5]) onQ) ≠ look [] (copied "AttributesNSImpl" ["_attrs", "_qnames"] (tell [ob 5]) onQ)) : ¬L0 CopyNSAt p := no0 copyNS_iff [] _ _ d
/-- The names are dropped. -/
theorem cns_wrong1 : ¬L0 CopyNSAt (copied "AttributesNSImpl" ["_attrs"]) := cns_wrong (by decide +kernel)
/-- The two mappings change places. -/
theorem cns_wrong2 : ¬L0 CopyNSAt (copied "AttributesNSImpl" ["_qnames", "_attrs"]) := cns_wrong (by decide +kernel)
/-- The same object is given. -/
theorem cns_wrong3 : ¬L0 CopyNSAt (return cls "self") := cns_wrong (by decide +kernel)
def attrsN : List String := ["self._attrs", "self._qnames", "the missing key"]
theorem nsi_wrong {p : V → V → M V} (d : look attrsN (p (.obj 1) (.obj 2) (tell []) e0) ≠ look attrsN (nsInit (.obj 1) (.obj 2) (tell []) e0)) : ¬NSInitLaw p := fun L => d (by rw [L]; rfl)
theorem nsi_wrong1 : ¬NSInitLaw (fun a q => nsInit q a) := nsi_wrong (by decide +kernel)
/-- The names are dropped, as by AttributesImpl. -/
theorem nsi_wrong2 : ¬NSInitLaw (fun a _ => setsA "self._attrs" a) := nsi_wrong (by decide +kernel)
/-- The mapping is copied. -/
theorem nsi_wrong3 : ¬NSInitLaw (fun a q => do nsInit (← call "dict" [a]) q) := nsi_wrong (by decide +kernel)
def names2 : A := .ok (V.list [Dt.tupleV [.int 1, st "p:a"], Dt.tupleV [.int 2, st "p:b"], Dt.tupleV [.int 3, st "p:b"]])
theorem vbq_wrong {p : Nat → V → M V} (k l) (d : look attrsN (p 3 k (tell l) onQ) ≠ look attrsN (valueByQ 3 k (tell l) onQ)) : ¬Each1 ValueByQAt p := fun L => no1 (At := ValueByQAt 3) valueByQ_iff k attrsN _ _ d (L.1 3)
/-- The name of the namespace is given, as by the other function. -/
theorem vbq_wrong1 : ¬Each1 ValueByQAt nameByQ := vbq_wrong (st "p:b") [names2] (by decide +kernel)
/-- None for a name that is not there -/
theorem vbq_wrong2 : ¬Each1 ValueByQAt (fun n k => tryX (valueByQ n k) ["KeyError"] fun _ => return .none) := vbq_wrong (st "c") [names2] (by decide +kernel)
/-- The last pair with the name counts. -/
theorem vbq_wrong3 : ¬Each1 ValueByQAt (fun n k => relog "[]" (fun c => { c with args := [.obj 1, .int 3] }) (valueByQ n k)) := vbq_wrong (st "p:b") [names2] (by decide +kernel)
/-- The name is looked up in the attributes at once. -/
theorem vbq_wrong4 : ¬Each1 ValueByQAt (fun _ k => asks "AttributesNSImpl" "_attrs" "[]" [k]) := vbq_wrong (st "p:b") [names2] (by decide +kernel)
theorem nbq_wrong {p : Nat → V → M V} (k l) (d : look attrsN (p 3 k (tell l) onQ) ≠ look attrsN (nameByQ 3 k (tell l) onQ)) : ¬Each1 NameByQAt p := fun L => no1 (At := NameByQAt 3) nameByQ_iff k attrsN _ _ d (L.1 3)
/-- The value is given. -/
theorem nbq_wrong1 : ¬Each1 NameByQAt valueByQ := nbq_wrong (st "p:b") [names2] (by decide +kernel)
/-- The name itself is given, as by AttributesImpl. -/
theorem nbq_wrong2 : ¬Each1 NameByQAt (fun n k => do let _ ← nameByQ n k; return k) := nbq_wrong (st "p:b") [names2] (by decide +kernel)
/-- The last pair with the name counts. -/
theorem nbq_wrong3 : ¬Each1 NameByQAt (fun n k => do let r ← nameByQ n k; if r = .int 2 then return .int 3 else return r) := nbq_wrong (st "p:b") [names2] (by decide +kernel)
/-- The KeyError has no name. -/
theorem nbq_wrong4 : ¬Each1 NameByQAt (fun n k => tryX (nameByQ n k) ["KeyError"] fun _ => noKey .none) := nbq_wrong (st "c") [names2] (by decide +kernel)

/-! ### XMLFilterBase -/
theorem fii_wrong {p : O → M V} (a l) (d : look attrsR (p a (tell l) e0) ≠ look attrsR (filterInitA a (tell l) e0)) : ¬FilterInitLaw p := fun L => no0 (At := FilterInitAt (dflt a .none)) (m := filterInitA a) filterInit_iff attrsR _ _ d (L a _ (arg_iff.2 rfl))
/-- The parent is dropped. -/
theorem fii_wrong1 : ¬FilterInitLaw (fun _ => filterInitA none) := fii_wrong (some (.obj 9)) four (by decide +kernel)
/-- A parent that is left out is a new reader. -/
theorem fii_wrong2 : ¬FilterInitLaw (fun a => do let p ← (match a with | some a => return a | none => call "XMLReader"); filterInitA (some p)) := fii_wrong none four (by decide +kernel)
/-- XMLReader.__init__ is left out. -/
theorem fii_wrong3 : ¬FilterInitLaw (fun a => setsA "self._parent" (dflt a .none)) := fii_wrong none four (by decide +kernel)
theorem fpa_wrong {p : V → M V} (v l) (d : look [] (p (.obj 9) (tell l) (onH "_parent" v)) ≠ look [] (filterParse (.obj 9) (tell l) (onH "_parent" v))) : ¬L1 FilterParseAt p := no1 filterParse_iff (.obj 9) [] _ _ d
/-- The parent gets the handlers of the filter, and not the filter. -/
theorem fpa_wrong1 : ¬L1 FilterParseAt (fun v => relog "setContentHandler" (fun c => { c with args := [.obj 1, .none] }) (filterParse v)) := fpa_wrong (.obj 1) [] (by decide +kernel)
/-- One of the four is left out. -/
theorem fpa_wrong2 : ¬L1 FilterParseAt (without "setDTDHandler" ∘ filterParse) := fpa_wrong (.obj 1) [] (by decide +kernel)
/-- The answer of the parent is given. -/
theorem fpa_wrong3 : ¬L1 FilterParseAt (fun v => do let _ ← filterParse v; return .int 5) := fpa_wrong (.obj 1) [okN, okN, okN, okN, .ok (.int 5)] (by decide +kernel)
/-- Without a parent nothing happens. -/
theorem fpa_wrong4 : ¬L1 FilterParseAt (fun v => tryX (filterParse v) ["AttributeError"] fun _ => return .none) := fpa_wrong .none [] (by decide +kernel)
/-- The source is prepared by the filter. -/
theorem fpa_wrong5 : ¬L1 FilterParseAt (fun v => do filterParse (← call "prepare_input_source" [v])) := fpa_wrong (.obj 1) [] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
