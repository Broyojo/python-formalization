import PyLean.TextLibs.Sx.ReaderWrong
import PyLean.TextLibs.Sx.Xml

/-! The laws of Sx/Gen.lean and Sx/Xml.lean (Lib/xml/sax/saxutils.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws. n is the number of turns of a loop: the law holds for each, and more turns change nothing when some are enough. -/
def Loops (At : Nat → World → S → R V → Prop) (p : Nat → M V) : Prop := (∀ n, L0 (At n) (p n)) ∧ Settled p
/-- f(data, entities={}) -/
def EntLaw (At : Nat → V → V → World → S → R V → Prop) (p : Nat → V → O → M V) : Prop := ∀ d e e', Arg e (dictV []) e' → Loops (fun n => At n e' d) fun n => p n d e
def DictReplaceLaw (p : Nat → V → V → M V) : Prop := ∀ t d, Loops (fun n => DictReplaceAt n t d) fun n => p n t d
def escapeA (n : Nat) (d : V) (e : O) : M V := escapeE n (dflt e (dictV [])) d
def unescapeA (n : Nat) (d : V) (e : O) : M V := unescapeE n (dflt e (dictV [])) d
def quoteA (n : Nat) (d : V) (e : O) : M V := quoteE n (dflt e (dictV [])) d
/-- The replace of an object gives no dict in which a key is an object with the hash of a text and an == of its own. -/
def PlainKeys (w : World) : Prop := ∀ c s r, c.fn = cs "replace" → (w.run c s).1 = .ok r → ∀ l, pairsOf r = some l → ∀ p ∈ l, ∀ n, p.1 = .obj n → (w.run c s).2 (hashSlot n) = none
/-- quoteattr(data, entities={}), for such a world -/
def QuoteLaw (p : Nat → V → O → M V) : Prop := ∀ d e e', Arg e (dictV []) e' → (∀ n w s, PlainKeys w → QuoteEAt n e' d w s (p n d e w s)) ∧ Settled fun n => p n d e
/-- In the order of the file: __dict_replace, escape, unescape, quoteattr -/
def EscapeHere : Prop := DictReplaceLaw dictReplace ∧ EntLaw EscapeEAt escapeA ∧ EntLaw UnescapeEAt unescapeA ∧ QuoteLaw quoteA
theorem escapeHere : EscapeHere := ⟨fun _ _ => ⟨fun _ _ _ => dictReplace_iff.2 rfl, settled fun _ => dictReplace_le⟩, fun _ _ _ a => ⟨fun _ _ _ => by rw [arg_iff.1 a]; exact escapeE_iff.2 rfl, settled fun _ => escapeE_le⟩,
  fun _ _ _ a => ⟨fun _ _ _ => by rw [arg_iff.1 a]; exact unescapeE_iff.2 rfl, settled fun _ => unescapeE_le⟩, fun _ _ _ a => ⟨fun _ _ _ _ => by rw [arg_iff.1 a]; exact quoteE_iff.2 rfl, settled fun _ => quoteE_le⟩⟩
/-- _gettextwriter, and what a call of the functions gives that it makes itself: _wrapper.__getattr__(name) is getattr(out, name), the close of a _wrapper gives None, and the writable of a buffer True. -/
def WrapLaw (p : V → V → M V) : Prop := ∀ o n w s, p o n w s = w.ask "getattr" [o, n] s
def GivesAt (v : V) (p : M V) : Prop := ∀ w s, p w s = (.ok v, s)
def WriterHere : Prop := L2 TextWriterAt textWriter ∧ WrapLaw wrapperAttr ∧ GivesAt .none lambdaNone ∧ GivesAt (.bool true) lambdaTrue
theorem writerHere : WriterHere := ⟨fun _ _ _ _ => textWriter_iff.2 rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- prepare_input_source(source, base="") -/
def PrepareLaw (p : V → O → M V) : Prop := ∀ x b b', Arg b (st "") b' → L0 (PrepareAt x b') (p x b)
def prepareA (x : V) (b : O) : M V := prepare x (dflt b (st ""))
def PrepareHere : Prop := PrepareLaw prepareA
theorem prepareHere : PrepareHere := fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact prepare_iff.2 rfl
/-- XMLGenerator(out=None, encoding="iso-8859-1", short_empty_elements=False) -/
def XmlInitLaw (p : O → O → O → M V) : Prop := ∀ a b c a' b' c', Arg a V.none a' → Arg b (st "iso-8859-1") b' → Arg c (V.bool false) c' → L0 (XmlInitAt a' b' c') (p a b c)
def xmlInitA (a b c : O) : M V := xmlInit (dflt a .none) (dflt b (st "iso-8859-1")) (dflt c (.bool false))
/-- _finish_pending_start_element(endElement=False) -/
def FinishLaw (p : O → M V) : Prop := ∀ e e', Arg e (V.bool false) e' → L0 (FinishAt e') (p e)
def finishA (e : O) : M V := finishTag (dflt e (.bool false))
def StartLaw (p : Nat → V → V → M V) : Prop := ∀ k a, Loops (fun n => StartElementAt n k a) fun n => p n k a
def StartNSLaw (p : Nat → V → V → V → M V) : Prop := ∀ k q a, Loops (fun n => StartElementNSAt n k q a) fun n => p n k q a
/-- In the order of the file: the fourteen of XMLGenerator -/
def XmlHere : Prop := XmlInitLaw xmlInitA ∧ L1 QnameAt qname ∧ FinishLaw finishA ∧ L0 StartDocAt startDoc ∧ L0 EndDocAt endDoc ∧ L2 StartPrefixAt startPrefix ∧ L1 EndPrefixAt endPrefix ∧ StartLaw startElement ∧ L1 EndElementAt endElement ∧ StartNSLaw startElementNS ∧ L2 EndElementNSAt endElementNS ∧
  L1 CharactersAt characters ∧ L1 WhitespaceAt whitespace ∧ L2 InstructionAt instruction
theorem xmlHere : XmlHere := ⟨fun _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact xmlInit_iff.2 rfl, fun _ _ _ => qname_iff.2 rfl, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact finish_iff.2 rfl, fun _ _ => startDoc_iff.2 rfl, fun _ _ => endDoc_iff.2 rfl,
  fun _ _ _ _ => startPrefix_iff.2 rfl, fun _ _ _ => endPrefix_iff.2 rfl, fun k a => ⟨fun _ _ _ => startElement_iff.2 rfl, startElement_settled k a⟩, fun _ _ _ => endElement_iff.2 rfl, fun k q a => ⟨fun _ _ _ => startElementNS_iff.2 rfl, startElementNS_settled k q a⟩, fun _ _ _ _ => endElementNS_iff.2 rfl,
  fun _ _ _ => characters_iff.2 rfl, fun _ _ _ => whitespace_iff.2 rfl, fun _ _ _ _ => instruction_iff.2 rfl⟩

/-! ### __dict_replace, escape, unescape, quoteattr -/
def ents (l : List (String × String)) : V := dictV (l.map fun p => (st p.1, st p.2))
theorem dre_wrong {p : Nat → V → V → M V} (t d l) (h : look [] (p 5 t d (tell l) e0) ≠ look [] (dictReplace 5 t d (tell l) e0)) : ¬DictReplaceLaw p := fun L => no0 (At := DictReplaceAt 5 t d) (m := dictReplace 5 t d) dictReplace_iff [] _ _ h ((L t d).1 5)
/-- Only the first place of a key is replaced. -/
theorem dre_wrong1 : ¬DictReplaceLaw (fun n t d => do let r ← dictReplace n t d; if r = st "bb" then return st "ba" else return r) := dre_wrong (st "aa") (ents [("a", "b")]) [] (by decide +kernel)
/-- All keys are replaced at once, so that a later key does not see what an earlier one has put there. -/
theorem dre_wrong2 : ¬DictReplaceLaw (fun n t d => match t, pairsOf d with | .str t, some l => return .str (t.flatMap fun c => match l.find? fun p => decide (p.1 = .str [c]) with | some (_, .str v) => v | _ => [c]) | _, _ => dictReplace n t d) := dre_wrong (st "a") (ents [("a", "b"), ("b", "c")]) [] (by decide +kernel)
/-- An empty key is passed over. -/
theorem dre_wrong3 : ¬DictReplaceLaw (fun n t d => dictReplace n t (match pairsOf d with | some l => dictV (l.filter fun p => decide (p.1 ≠ st "")) | none => d)) := dre_wrong (st "ab") (ents [("", "-")]) [] (by decide +kernel)
/-- A value that is no text is made one. -/
theorem dre_wrong4 : ¬DictReplaceLaw (fun n t d => dictReplace n t (match pairsOf d with | some l => dictV (l.map fun p => (p.1, if p.2 = .int 5 then st "5" else p.2)) | none => d)) := dre_wrong (st "a") (dictV [(st "a", .int 5)]) [] (by decide +kernel)
theorem ent_wrong {At : Nat → V → V → World → S → R V → Prop} {m p : Nat → V → O → M V} (hm : ∀ {d e w s y}, At 5 (dflt e (dictV [])) d w s y ↔ y = m 5 d e w s) (d e l) (h : look [] (p 5 d e (tell l) e0) ≠ look [] (m 5 d e (tell l) e0)) : ¬EntLaw At p :=
  fun L => no0 (At := At 5 (dflt e (dictV [])) d) (m := m 5 d e) hm [] _ _ h ((L d e _ (arg_iff.2 rfl)).1 5)
theorem esc_wrong {p} (d e l) (h : look [] (p 5 d e (tell l) e0) ≠ look [] (escapeA 5 d e (tell l) e0)) : ¬EntLaw EscapeEAt p := ent_wrong escapeE_iff d e l h
/-- The entities are dropped. -/
theorem esc_wrong1 : ¬EntLaw EscapeEAt (fun n d _ => escapeA n d none) := esc_wrong (st "a") (some (ents [("a", "b")])) [] (by decide +kernel)
/-- & comes last, so that the & of the others is written again. -/
theorem esc_wrong2 : ¬EntLaw EscapeEAt (fun n d e => do extra n (dflt e (dictV [])) (← replaceV 38 (cs "&amp;") (← replaceV 60 (cs "&lt;") (← replaceV 62 (cs "&gt;") d)))) := esc_wrong (st "<") none [] (by decide +kernel)
/-- > stays, as it needs no entity. -/
theorem esc_wrong3 : ¬EntLaw EscapeEAt (fun n d e => do extra n (dflt e (dictV [])) (← replaceV 60 (cs "&lt;") (← replaceV 38 (cs "&amp;") d))) := esc_wrong (st "]]>") none [] (by decide +kernel)
/-- The entities come first. -/
theorem esc_wrong4 : ¬EntLaw EscapeEAt (fun n d e => do escapeA n (← extra n (dflt e (dictV [])) d) none) := esc_wrong (st "a") (some (ents [("a", "&#97;")])) [] (by decide +kernel)
/-- What is no text is made one. -/
theorem esc_wrong5 : ¬EntLaw EscapeEAt (fun n d e => do escapeA n (.str (← strN d)) e) := esc_wrong (.int 5) none [] (by decide +kernel)
/-- A " becomes an entity too. -/
theorem esc_wrong6 : ¬EntLaw EscapeEAt (fun n d e => do replaceV 34 (cs "&quot;") (← escapeA n d e)) := esc_wrong (st "\"") none [] (by decide +kernel)
theorem une_wrong {p} (d e l) (h : look [] (p 5 d e (tell l) e0) ≠ look [] (unescapeA 5 d e (tell l) e0)) : ¬EntLaw UnescapeEAt p := ent_wrong unescapeE_iff d e l h
/-- & comes first. -/
theorem une_wrong1 : ¬EntLaw UnescapeEAt (fun n d e => do unescapeA n (← replaceAny d (st "&amp;") (st "&")) e) := une_wrong (st "&amp;lt;") none [] (by decide +kernel)
/-- The entities are dropped. -/
theorem une_wrong2 : ¬EntLaw UnescapeEAt (fun n d _ => unescapeA n d none) := une_wrong (st "a") (some (ents [("a", "b")])) [] (by decide +kernel)
/-- The entities come behind &. -/
theorem une_wrong3 : ¬EntLaw UnescapeEAt (fun n d e => do extra n (dflt e (dictV [])) (← unescapeA n d none)) := une_wrong (st "&amp;#10;") (some (ents [("&#10;", "\n")])) [] (by decide +kernel)
/-- &quot; is known without entities. -/
theorem une_wrong4 : ¬EntLaw UnescapeEAt (fun n d e => do unescapeA n (← replaceAny d (st "&quot;") (st "\"")) e) := une_wrong (st "&quot;") none [] (by decide +kernel)
/-- No answer of the script is a dict with an object as a key. -/
def plainAll (l : List A) : Bool := l.all fun a => match a with | .ok r => (match pairsOf r with | some q => q.all fun p => !isObj p.1 | none => true) | .error _ => true
theorem plain_tell {l : List A} (h : plainAll l = true) : PlainKeys (tell l) := by
  intro c s r _ e q hq p hp n hn
  have e : l.getD s.log.length (.ok .none) = .ok r := e
  by_cases k : s.log.length < l.length
  · have m : (.ok r : A) ∈ l := by rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k]; exact List.getElem_mem k
    have a := List.all_eq_true.1 h _ m
    simp only [hq, List.all_eq_true] at a
    have b := a p hp
    rw [hn] at b; cases b
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at e
    cases e; cases hq
theorem quo_no {p : Nat → V → O → M V} (d e l) (s : S) (h : look [] (p 5 d e (tell l) s) ≠ look [] (quoteA 5 d e (tell l) s)) (u : plainAll l = true := by decide +kernel) : ¬QuoteLaw p := fun L =>
  law_wrong (At := QuoteEAt 5 (dflt e (dictV [])) d) (p := p 5 d e) (m := quoteA 5 d e) (fun _ _ _ => quoteE_iff) [] (tell l) s h ((L d e _ (arg_iff.2 rfl)).1 5 _ _ (plain_tell u))
theorem quo_wrong {p} (d e l) (h : look [] (p 5 d e (tell l) e0) ≠ look [] (quoteA 5 d e (tell l) e0)) (u : plainAll l = true := by decide +kernel) : ¬QuoteLaw p := quo_no d e l e0 h u
/-- Always in " -/
theorem quo_wrong1 : ¬QuoteLaw (fun n d e => do wrapS [34] (← replaceV 34 (cs "&quot;") (← escapeE n (← withThree (dflt e (dictV []))) d)) [34]) := quo_wrong (st "\"") none [] (by decide +kernel)
/-- A newline stays. -/
theorem quo_wrong2 : ¬QuoteLaw (fun n d e => do let r ← quoteA n d e; if r = st "\"&#10;\"" then return st "\"\n\"" else return r) := quo_wrong (st "\n") none [] (by decide +kernel)
/-- The entities of the caller win for \n. -/
theorem quo_wrong3 : ¬QuoteLaw (fun n d e => quoteA n d (match e with | some e => if e = ents [("\n", "x")] then some (ents [("\n", "x"), ("&#10;", "x")]) else some e | none => none)) := quo_wrong (st "\n") (some (ents [("\n", "x")])) [] (by decide +kernel)
/-- The entities are dropped. -/
theorem quo_wrong4 : ¬QuoteLaw (fun n d _ => quoteA n d none) := quo_wrong (st "a") (some (ents [("a", "b")])) [] (by decide +kernel)
/-- With both quotes, ' becomes the entity. -/
theorem quo_wrong5 : ¬QuoteLaw (fun n d e => do let r ← quoteA n d e; if r = st "\"&quot;'\"" then return st "'\"&apos;'" else return r) := quo_wrong (st "\"'") none [] (by decide +kernel)
/-- None as the entities is no mapping to add to: it is taken as none given. -/
theorem quo_wrong6 : ¬QuoteLaw (fun n d e => quoteA n d (if e = some .none then none else e)) := quo_wrong (st "a") (some .none) [] (by decide +kernel)

/-! ### _gettextwriter -/
theorem gtw_wrong {p : V → V → M V} (o l) (h : look [] (p o (st "utf-8") (tell l) e0) ≠ look [] (textWriter o (st "utf-8") (tell l) e0)) : ¬L2 TextWriterAt p := no2 (At := TextWriterAt) textWriter_iff o (st "utf-8") [] _ _ h
/-- isinstance says no three times; then the buffer, its write, seekable and tell -/
def plainOut : List A := [no_, no_, no_, okN, ob 5, ob 6, ob 7, ob 8]
/-- Without errors='xmlcharrefreplace' -/
theorem gtw_wrong1 : ¬L2 TextWriterAt (fun o e => relog "io.TextIOWrapper" (fun c => { c with kw := c.kw.filter fun k => k.1 != cs "errors" }) (textWriter o e)) := gtw_wrong (.obj 1) plainOut (by decide +kernel)
/-- The encoding is dropped. -/
theorem gtw_wrong2 : ¬L2 TextWriterAt (fun o _ => textWriter o .none) := gtw_wrong (.obj 1) plainOut (by decide +kernel)
/-- An out without seekable is an error. -/
theorem gtw_wrong3 : ¬L2 TextWriterAt (fun o e w s => match textWriter o e w s with | (r, t) => if t.log.length = 7 then (.error (attrX .none "seekable"), t) else (r, t)) := gtw_wrong (.obj 1) [no_, no_, no_, okN, ob 5, .error (attrX .none "seekable")] (by decide +kernel)
/-- A file of bytes goes to TextIOWrapper itself, which closes it later. -/
theorem gtw_wrong4 : ¬L2 TextWriterAt (fun o e => relog "io.TextIOWrapper" (fun c => { c with args := [o] }) (textWriter o e)) := gtw_wrong (.obj 1) [no_, no_, yes_, ob 5] (by decide +kernel)
/-- None is no out. -/
theorem gtw_wrong5 : ¬L2 TextWriterAt (fun o e => if o = .none then raise (attrX .none "write") else textWriter o e) := gtw_wrong .none [ob 1] (by decide +kernel)
/-- A StreamWriter is wrapped too. -/
theorem gtw_wrong6 : ¬L2 TextWriterAt (fun o e => do let r ← textWriter o e; if r = o then textIO o e else return r) := gtw_wrong (.obj 1) [no_, yes_, ob 5] (by decide +kernel)

theorem wrap_wrong {p : V → V → M V} (l) (h : look [] (p (.obj 1) (st "a") (tell l) e0) ≠ look [] (wrapperAttr (.obj 1) (st "a") (tell l) e0)) : ¬WrapLaw p := fun L => h (congrArg (look []) (L _ _ _ _))
/-- A name that out does not have gives None. -/
theorem wrap_wrong1 : ¬WrapLaw (fun o n => tryX (wrapperAttr o n) ["AttributeError"] fun _ => return .none) := wrap_wrong [.error (attrX .none "a")] (by decide +kernel)
/-- The answer is dropped. -/
theorem wrap_wrong2 : ¬WrapLaw (fun o n => do let _ ← wrapperAttr o n; return .none) := wrap_wrong [ob 5] (by decide +kernel)
/-- The name is dropped. -/
theorem wrap_wrong3 : ¬WrapLaw (fun o _ => wrapperAttr o (st "write")) := wrap_wrong [] (by decide +kernel)
theorem lam_wrong {v : V} {p : M V} (h : look ["self.x"] (p (tell []) e0) ≠ look ["self.x"] (.ok v, e0)) : ¬GivesAt v p := fun L => h (congrArg (look ["self.x"]) (L _ _))
/-- The other constant, a call of out, a changed state, for both -/
theorem lam_wrong1 : ¬GivesAt .none lambdaTrue ∧ ¬GivesAt (.bool true) lambdaNone := ⟨lam_wrong (by decide +kernel), lam_wrong (by decide +kernel)⟩
theorem lam_wrong2 : ¬GivesAt .none (call "close" [.obj 1]) ∧ ¬GivesAt (.bool true) (do let _ ← call "writable" [.obj 1]; return .bool true) := ⟨lam_wrong (by decide +kernel), lam_wrong (by decide +kernel)⟩
theorem lam_wrong3 : ¬GivesAt .none (do set "self.x" (.int 1); return .none) ∧ ¬GivesAt (.bool true) (do set "self.x" (.int 1); return .bool true) := ⟨lam_wrong (by decide +kernel), lam_wrong (by decide +kernel)⟩

/-! ### prepare_input_source -/
theorem pis_wrong {p : V → O → M V} (x b l) (h : look [] (p x b (tell l) e0) ≠ look [] (prepareA x b (tell l) e0)) : ¬PrepareLaw p := fun L => no0 (At := PrepareAt x (dflt b (st ""))) (m := prepareA x b) prepare_iff [] _ _ h (L x b _ (arg_iff.2 rfl))
/-- A text: the source, its two streams, its id, normpath, dirname, join, isfile, and the rest -/
def byText (file : A) : List A := [ob 1, okN, okN, .ok (st "a"), .ok (st "n"), .ok (st "d"), .ok (st "d/a"), file, ob 5, ob 6, ob 7, ob 8, ob 9]
/-- The base is dropped. -/
theorem pis_wrong1 : ¬PrepareLaw (fun x _ => prepareA x none) := pis_wrong (st "a") (some (st "b")) (byText no_) (by decide +kernel)
/-- A file beside the base is not looked for. -/
theorem pis_wrong2 : ¬PrepareLaw (fun x b => relog "os.path.isfile" (fun c => { c with args := [st "a"] }) (prepareA x b)) := pis_wrong (st "a") none (byText yes_) (by decide +kernel)
/-- The file is opened as a text. -/
theorem pis_wrong3 : ¬PrepareLaw (fun x b => relog "open" (fun c => { c with args := c.args.take 1 }) (prepareA x b)) := pis_wrong (st "a") none (byText yes_) (by decide +kernel)
/-- The URL is not joined to the base. -/
theorem pis_wrong4 : ¬PrepareLaw (fun x b => without "urllib.parse.urljoin" (prepareA x b)) := pis_wrong (st "a") none (byText no_) (by decide +kernel)
/-- A path-like object is not made a text. -/
theorem pis_wrong5 : ¬PrepareLaw (fun x b => without "os.fspath" (prepareA x b)) := pis_wrong (.obj 1) none [yes_, .ok (st "a"), ob 2, ob 3] (by decide +kernel)
/-- A file is always a byte stream. -/
theorem pis_wrong6 : ¬PrepareLaw (fun x b => relog "setCharacterStream" (fun c => { c with fn := cs "setByteStream" }) (prepareA x b)) := pis_wrong (.obj 1) none [no_, no_, yes_, ob 2, .ok (st ""), okN, no_, ob 3] (by decide +kernel)
/-- The name of a file is its id also when it is a number. -/
theorem pis_wrong7 : ¬PrepareLaw (fun x b w s => match prepareA x b w s with | (r, t) => (r, { t with log := t.log ++ [⟨cs "setSystemId", [.obj 2, .int 3], []⟩] })) := pis_wrong (.obj 1) none [no_, no_, yes_, ob 2, .ok (st ""), okN, yes_, .ok (.int 3), ob 3] (by decide +kernel)

/-! ### XMLGenerator -/
def attrsX : List String := ["_locator", "_write", "_flush", "_current_context", "_ns_contexts", "_undeclared_ns_maps", "_encoding", "_short_empty_elements", "_pending_start_element"].map ("self." ++ ·) ++ ["object 0", "object 1", "object 2", "object 3", "the next object", "the missing key"]
def genS (short pending : Bool := false) (maps : List V := []) : S := have_ [("self._write", .obj 1), ("self._flush", .obj 2), ("self._current_context", refV 0), ("self._ns_contexts", refV 1), ("self._undeclared_ns_maps", refV 2), ("self._encoding", st "latin-1"), ("self._short_empty_elements", .bool short), ("self._pending_start_element", .bool pending),
  ("object 0", dictV [(st "u", st "p"), (st "v", st ""), (.none, st "q")]), ("object 1", V.list [refV 0]), ("object 2", V.list maps), ("the next object", .int 3)]
theorem xin_wrong {p : O → O → O → M V} (a b c l) (h : look attrsX (p a b c (tell l) (have_ [("the next object", .int 0)])) ≠ look attrsX (xmlInitA a b c (tell l) (have_ [("the next object", .int 0)]))) : ¬XmlInitLaw p :=
  fun L => no0 (At := XmlInitAt (dflt a .none) (dflt b (st "iso-8859-1")) (dflt c (.bool false))) (m := xmlInitA a b c) xmlInit_iff attrsX _ _ h (L a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl))
/-- The default is utf-8. -/
theorem xin_wrong1 : ¬XmlInitLaw (fun a b c => xmlInitA a (some (dflt b (st "utf-8"))) c) := xin_wrong none none none [ob 1, ob 2, ob 3] (by decide +kernel)
/-- short_empty_elements is dropped. -/
theorem xin_wrong2 : ¬XmlInitLaw (fun a b _ => xmlInitA a b none) := xin_wrong none none (some (.bool true)) [ob 1, ob 2, ob 3] (by decide +kernel)
/-- The current context is another dict than the one of _ns_contexts. -/
theorem xin_wrong3 : ¬XmlInitLaw (fun a b c => do let _ ← xmlInitA a b c; let d ← fresh (dictV []); keep [("self._current_context", d)]) := xin_wrong none none none [ob 1, ob 2, ob 3] (by decide +kernel)
/-- The xml prefix is there from the start. -/
theorem xin_wrong4 : ¬XmlInitLaw (fun a b c => do let _ ← xmlInitA a b c; writeTo (refV 0) (ents [("http://www.w3.org/XML/1998/namespace", "xml")])) := xin_wrong none none none [ob 1, ob 2, ob 3] (by decide +kernel)
/-- write is kept as the text writer itself. -/
theorem xin_wrong5 : ¬XmlInitLaw (fun a b c => do let _ ← xmlInitA a b c; keep [("self._write", .obj 1)]) := xin_wrong none none none [ob 1, ob 2, ob 3] (by decide +kernel)
theorem qna_wrong {p : V → M V} (v l) (h : look attrsX (p v (tell l) (genS)) ≠ look attrsX (qname v (tell l) (genS))) : ¬L1 QnameAt p := no1 qname_iff v attrsX _ _ h
def named (a b : String) : V := Dt.tupleV [st a, st b]
/-- The empty prefix is written with its colon. -/
theorem qna_wrong1 : ¬L1 QnameAt (fun v => do let r ← qname v; if v = named "v" "a" then return st ":a" else return r) := qna_wrong (named "v" "a") [] (by decide +kernel)
/-- An unknown namespace gives the local name. -/
theorem qna_wrong2 : ¬L1 QnameAt (fun v => tryX (qname v) ["KeyError"] fun _ => Po.nth 1 v) := qna_wrong (named "w" "a") [] (by decide +kernel)
/-- The xml namespace is not known without a declaration. -/
theorem qna_wrong3 : ¬L1 QnameAt (fun v => do let r ← qname v; if r = st "xml:a" then noKey (← Po.nth 0 v) else return r) := qna_wrong (named "http://www.w3.org/XML/1998/namespace" "a") [] (by decide +kernel)
/-- A name without a namespace gets the prefix of None. -/
theorem qna_wrong4 : ¬L1 QnameAt (fun v => do let r ← qname v; if v = Dt.tupleV [.none, st "a"] then return st "q:a" else return r) := qna_wrong (Dt.tupleV [.none, st "a"]) [] (by decide +kernel)
theorem fin_wrong {p : O → M V} (e s l) (h : look attrsX (p e (tell l) s) ≠ look attrsX (finishA e (tell l) s)) : ¬FinishLaw p := fun L => no0 (At := FinishAt (dflt e (.bool false))) (m := finishA e) finish_iff attrsX _ _ h (L e _ (arg_iff.2 rfl))
/-- endElement=True writes '/>'. -/
theorem fin_wrong1 : ¬FinishLaw (fun e => if e = some (.bool true) then relog "call" (fun c => { c with args := [.obj 1, st "/>"] }) (finishA e) else finishA e) := fin_wrong (some (.bool true)) (genS true true) [] (by decide +kernel)
/-- It writes always. -/
theorem fin_wrong2 : ¬FinishLaw (fun e => seen "self._pending_start_element" (.bool true) (finishA e)) := fin_wrong none (genS) [] (by decide +kernel)
/-- The mark is taken away before the write, so that it is gone after an error too. -/
theorem fin_wrong3 : ¬FinishLaw (fun e => do let p ← gen "_pending_start_element"; ifV p (do let _ ← keep [("self._pending_start_element", .bool false)]; writeX (return st ">")) (finishA e)) := fin_wrong none (genS true true) [boom] (by decide +kernel)
theorem sdo_wrong {p : M V} (l) (h : look attrsX (p (tell l) (genS)) ≠ look attrsX (startDoc (tell l) (genS))) : ¬L0 StartDocAt p := no0 startDoc_iff attrsX _ _ h
/-- Without a newline -/
theorem sdo_wrong1 : ¬L0 StartDocAt (writeX (do let e ← gen "_encoding"; wrapS (cs "<?xml version=\"1.0\" encoding=\"") e (cs "\"?>"))) := sdo_wrong [] (by decide +kernel)
/-- The encoding is always utf-8. -/
theorem sdo_wrong2 : ¬L0 StartDocAt (seen "self._encoding" (st "utf-8") startDoc) := sdo_wrong [] (by decide +kernel)
/-- What write gives is given. -/
theorem sdo_wrong3 : ¬L0 StartDocAt (do let _ ← startDoc; return .int 5) := sdo_wrong [.ok (.int 5)] (by decide +kernel)
/-- An error of write is passed over. -/
theorem sdo_wrong4 : ¬L0 StartDocAt (tryX startDoc ["ValueError"] fun _ => return .none) := sdo_wrong [boom] (by decide +kernel)
theorem edo_wrong {p : M V} (s l) (h : look attrsX (p (tell l) s) ≠ look attrsX (endDoc (tell l) s)) : ¬L0 EndDocAt p := no0 endDoc_iff attrsX _ _ h
/-- A tag that waits is ended first. -/
theorem edo_wrong1 : ¬L0 EndDocAt (do let _ ← finishA none; endDoc) := edo_wrong (genS true true) [] (by decide +kernel)
/-- Nothing is flushed. -/
theorem edo_wrong2 : ¬L0 EndDocAt (return .none) := edo_wrong (genS) [] (by decide +kernel)
/-- An error of flush is passed over. -/
theorem edo_wrong3 : ¬L0 EndDocAt (tryX endDoc ["ValueError"] fun _ => return .none) := edo_wrong (genS) [boom] (by decide +kernel)
theorem spm_wrong {p : V → V → M V} (h : look attrsX (p (st "n") (st "w") (tell []) (genS)) ≠ look attrsX (startPrefix (st "n") (st "w") (tell []) (genS))) : ¬L2 StartPrefixAt p := no2 startPrefix_iff (st "n") (st "w") attrsX _ _ h
/-- The current dict itself goes to _ns_contexts, and not a copy. -/
theorem spm_wrong1 : ¬L2 StartPrefixAt (fun a b => do let r ← startPrefix a b; let _ ← writeTo (refV 1) (V.list [refV 0, refV 0]); return r) := spm_wrong (by decide +kernel)
/-- The pair is kept the other way round. -/
theorem spm_wrong2 : ¬L2 StartPrefixAt (fun a b => startPrefix b a) := spm_wrong (by decide +kernel)
/-- The pair does not wait for the next element. -/
theorem spm_wrong3 : ¬L2 StartPrefixAt (fun a b => do let r ← startPrefix a b; let _ ← writeTo (refV 2) .nil; return r) := spm_wrong (by decide +kernel)
/-- The copy gets the pair and becomes the current dict. -/
theorem spm_wrong4 : ¬L2 StartPrefixAt (fun a b => do let r ← startPrefix a b; set "self._current_context" (refV 3); return r) := spm_wrong (by decide +kernel)
theorem epm_wrong {p : V → M V} (s) (h : look attrsX (p (st "p") (tell []) s) ≠ look attrsX (endPrefix (st "p") (tell []) s)) : ¬L1 EndPrefixAt p := no1 endPrefix_iff (st "p") attrsX _ _ h
/-- The dict stays in _ns_contexts. -/
theorem epm_wrong1 : ¬L1 EndPrefixAt (fun v => do let _ ← endPrefix v; writeTo (refV 1) (V.list [refV 0])) := epm_wrong (genS) (by decide +kernel)
/-- One end too many does nothing. -/
theorem epm_wrong2 : ¬L1 EndPrefixAt (fun v => tryX (endPrefix v) ["IndexError"] fun _ => return .none) := epm_wrong (genS.put [(cs "object 1", .nil)]) (by decide +kernel)
/-- The prefix is taken out of the current dict. -/
theorem epm_wrong3 : ¬L1 EndPrefixAt (fun v => do let _ ← endPrefix v; writeTo (refV 0) (ents [("v", "")])) := epm_wrong (genS) (by decide +kernel)
def oneAttr : V := ents [("k", "<")]
theorem sel_wrong {p : Nat → V → V → M V} (a s l) (h : look attrsX (p 5 (st "e") a (tell l) s) ≠ look attrsX (startElement 5 (st "e") a (tell l) s)) : ¬StartLaw p := fun L => no0 (At := StartElementAt 5 (st "e") a) (m := startElement 5 (st "e") a) startElement_iff attrsX _ _ h ((L (st "e") a).1 5)
/-- The attributes are dropped. -/
theorem sel_wrong1 : ¬StartLaw (fun n k _ => startElement n k (dictV [])) := sel_wrong oneAttr (genS) [] (by decide +kernel)
/-- A tag that waits is not ended. -/
theorem sel_wrong2 : ¬StartLaw (fun n k a => without "self._finish_pending_start_element" (startElement n k a)) := sel_wrong oneAttr (genS) [] (by decide +kernel)
/-- The tag is ended at once with short_empty_elements too. -/
theorem sel_wrong3 : ¬StartLaw (fun n k a => seen "self._short_empty_elements" (.bool false) (startElement n k a)) := sel_wrong oneAttr (genS true) [] (by decide +kernel)
/-- The values are written as they are. -/
theorem sel_wrong4 : ¬StartLaw (fun n k a => relog "call" (fun c => if c.args = [.obj 1, st " k=\"&lt;\""] then { c with args := [.obj 1, st " k=\"<\""] } else c) (startElement n k a)) := sel_wrong oneAttr (genS) [] (by decide +kernel)
/-- An error of write is passed over. -/
theorem sel_wrong5 : ¬StartLaw (fun n k a => tryX (startElement n k a) ["ValueError"] fun _ => return .none) := sel_wrong oneAttr (genS) [okN, boom] (by decide +kernel)
theorem eel_wrong {p : V → M V} (s) (h : look attrsX (p (st "e") (tell []) s) ≠ look attrsX (endElement (st "e") (tell []) s)) : ¬L1 EndElementAt p := no1 endElement_iff (st "e") attrsX _ _ h
/-- A tag that waits is ended by '>' and an end tag. -/
theorem eel_wrong1 : ¬L1 EndElementAt (fun k => do let _ ← finishA none; writeX (wrapS (cs "</") k (cs ">"))) := eel_wrong (genS true true) (by decide +kernel)
/-- The mark stays. -/
theorem eel_wrong2 : ¬L1 EndElementAt (fun k => do let p ← gen "_pending_start_element"; ifV p (writeX (return st "/>")) (endElement k)) := eel_wrong (genS true true) (by decide +kernel)
/-- '<e/>' is written for each element. -/
theorem eel_wrong3 : ¬L1 EndElementAt (fun k => seen "self._pending_start_element" (.bool true) (endElement k)) := eel_wrong (genS) (by decide +kernel)
theorem sns_wrong {p : Nat → V → V → V → M V} (a s l) (h : look attrsX (p 5 (named "u" "e") .none a (tell l) s) ≠ look attrsX (startElementNS 5 (named "u" "e") .none a (tell l) s)) : ¬StartNSLaw p :=
  fun L => no0 (At := StartElementNSAt 5 (named "u" "e") .none a) (m := startElementNS 5 (named "u" "e") .none a) startElementNS_iff attrsX _ _ h ((L (named "u" "e") .none a).1 5)
def oneName : V := dictV [(named "u" "k", st "x")]
def nsS (short : Bool := false) : S := genS short false [Dt.tupleV [st "p", st "u"], Dt.tupleV [.none, st "v"]]
/-- finish, _qname, write, two declarations, _qname, write, '>' -/
def nsA : List A := [okN, .ok (st "p:e"), okN, okN, okN, .ok (st "p:k"), okN, okN]
/-- The namespaces are not declared. -/
theorem sns_wrong1 : ¬StartNSLaw (fun n k q a => relog "call" (fun c => if c.args = [.obj 1, st " xmlns:p=\"u\""] then { c with args := [.obj 1, st ""] } else c) (startElementNS n k q a)) := sns_wrong oneName (nsS) nsA (by decide +kernel)
/-- They stay, and are declared again by the next element. -/
theorem sns_wrong2 : ¬StartNSLaw (fun n k q a => do let r ← startElementNS n k q a; keep [("self._undeclared_ns_maps", refV 2)] >>= fun _ => return r) := sns_wrong oneName (nsS) nsA (by decide +kernel)
/-- The list is emptied, where the body makes a new one. -/
theorem sns_wrong3 : ¬StartNSLaw (fun n k q a => do let r ← startElementNS n k q a; let _ ← writeTo (refV 2) .nil; return r) := sns_wrong oneName (nsS) nsA (by decide +kernel)
/-- The default namespace is written with a colon. -/
theorem sns_wrong4 : ¬StartNSLaw (fun n k q a => relog "call" (fun c => if c.args = [.obj 1, st " xmlns=\"v\""] then { c with args := [.obj 1, st " xmlns:=\"v\""] } else c) (startElementNS n k q a)) := sns_wrong oneName (nsS) nsA (by decide +kernel)
/-- The attributes are dropped. -/
theorem sns_wrong5 : ¬StartNSLaw (fun n k q _ => startElementNS n k q (dictV [])) := sns_wrong oneName (nsS) nsA (by decide +kernel)
theorem ens_wrong {p : V → V → M V} (s l) (h : look attrsX (p (named "u" "e") (st "z:e") (tell l) s) ≠ look attrsX (endElementNS (named "u" "e") (st "z:e") (tell l) s)) : ¬L2 EndElementNSAt p := no2 endElementNS_iff (named "u" "e") (st "z:e") attrsX _ _ h
/-- The qname that the parser gives is written. -/
theorem ens_wrong1 : ¬L2 EndElementNSAt (fun _ q => endElement q) := ens_wrong (genS) [.ok (st "p:e")] (by decide +kernel)
/-- The mark is not looked at. -/
theorem ens_wrong2 : ¬L2 EndElementNSAt (fun k q => seen "self._pending_start_element" (.bool false) (endElementNS k q)) := ens_wrong (genS true true) [.ok (st "p:e")] (by decide +kernel)
/-- An unknown namespace is passed over. -/
theorem ens_wrong3 : ¬L2 EndElementNSAt (fun k q => tryX (endElementNS k q) ["KeyError"] fun _ => return .none) := ens_wrong (genS) [noKeyA] (by decide +kernel)
theorem cha_wrong {p : V → M V} (v l) (h : look attrsX (p v (tell l) (genS)) ≠ look attrsX (characters v (tell l) (genS))) : ¬L1 CharactersAt p := no1 characters_iff v attrsX _ _ h
/-- An empty text ends a tag that waits. -/
theorem cha_wrong1 : ¬L1 CharactersAt (fun v => if v = st "" then call "self._finish_pending_start_element" else characters v) := cha_wrong (st "") [] (by decide +kernel)
/-- The text is not escaped. -/
theorem cha_wrong2 : ¬L1 CharactersAt whitespace := cha_wrong (st "<") [] (by decide +kernel)
/-- Bytes are taken as utf-8, whatever the encoding is. -/
theorem cha_wrong3 : ¬L1 CharactersAt (fun v => seen "self._encoding" (st "utf-8") (characters v)) := cha_wrong (bytesV [195, 169]) [] (by decide +kernel)
/-- Bytes are written by their repr. -/
theorem cha_wrong4 : ¬L1 CharactersAt (fun v => do characters (.str (← strN v))) := cha_wrong (bytesV [97]) [] (by decide +kernel)
theorem whi_wrong {p : V → M V} (v l) (h : look attrsX (p v (tell l) (genS)) ≠ look attrsX (whitespace v (tell l) (genS))) : ¬L1 WhitespaceAt p := no1 whitespace_iff v attrsX _ _ h
/-- Nothing is written. -/
theorem whi_wrong1 : ¬L1 WhitespaceAt (fun _ => return .none) := whi_wrong (st " ") [] (by decide +kernel)
/-- The text is escaped. -/
theorem whi_wrong2 : ¬L1 WhitespaceAt characters := whi_wrong (st "<") [] (by decide +kernel)
/-- A tag that waits is not ended. -/
theorem whi_wrong3 : ¬L1 WhitespaceAt (without "self._finish_pending_start_element" ∘ whitespace) := whi_wrong (st " ") [] (by decide +kernel)
theorem pin_wrong {p : V → V → M V} (d l) (h : look attrsX (p (st "t") d (tell l) (genS)) ≠ look attrsX (instruction (st "t") d (tell l) (genS))) : ¬L2 InstructionAt p := no2 instruction_iff (st "t") d attrsX _ _ h
/-- The data is escaped. -/
theorem pin_wrong1 : ¬L2 InstructionAt (fun t d => do instruction t (← escapeE 0 (dictV []) d)) := pin_wrong (st "<") [] (by decide +kernel)
/-- Empty data has no space before it. -/
theorem pin_wrong2 : ¬L2 InstructionAt (fun t d => if d = st "" then relog "call" (fun c => { c with args := [.obj 1, st "<?t?>"] }) (instruction t d) else instruction t d) := pin_wrong (st "") [] (by decide +kernel)
/-- A tag that waits is not ended. -/
theorem pin_wrong3 : ¬L2 InstructionAt (fun t d => without "self._finish_pending_start_element" (instruction t d)) := pin_wrong (st "d") [] (by decide +kernel)
/-- An error of write is passed over. -/
theorem pin_wrong4 : ¬L2 InstructionAt (fun t d => tryX (instruction t d) ["ValueError"] fun _ => return .none) := pin_wrong (st "d") [okN, boom] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
