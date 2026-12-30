import PyLean.TextLibs.Sx.GenWrong
import PyLean.TextLibs.Sx.ExpatWrong

/-! Wrong functions for the unusual values of Sx/Keys.lean and of `%`: an instance of a subclass of tuple, containers of any depth, equal keys of other types, a key with an == of its own, the other names of a codec, and a split() that gives a tuple -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-- m does not know what the state says under n. -/
def blind (n : T) (m : M V) : M V := fun w s => m w { s with attrs := fun k => if k = n then none else s.attrs k }
/-- Object 9 is an instance of a subclass of tuple with two members. -/
def pairNine : List (T × V) := [(Dt.memberSlot 9, V.list [st "a", st "b"])]
def nine (m : M V) : M V := blind (Dt.memberSlot 9) m
/-- `[[...[5]...]]`, n deep -/
def nest : Nat → V | 0 => .int 5 | n + 1 => V.list [nest n]
/-- Where the answer is the text t, it is u. -/
def instead (t u : String) (m : M V) : M V := do let r ← m; if r = st t then return st u else return r
def five : V := Dt.Ut.fltV (F64.ofBits 0x4014000000000000)

/-! ### `'%s' % x` with an x of a subclass of tuple takes str(x) -/
theorem tup_wrong1 : ∀ x ∈ unkRows, ¬Unknown x.1 x.2 (fun n _ => nine (unknown x.1 n)) := fun x h L =>
  no0 (At := UnknownAt x.1 (.obj 9)) (m := unknown x.1 (.obj 9)) unknown_iff [] (tell []) (e0.put pairNine)
    ((by decide +kernel : ∀ x ∈ unkRows, look [] (nine (unknown x.1 (.obj 9)) (tell []) (e0.put pairNine)) ≠ look [] (unknown x.1 (.obj 9) (tell []) (e0.put pairNine))) x h) (L (.obj 9) _ ints_len)
theorem tup_wrong2 : ¬L1 GetFeatureAt (fun n => nine (getFeature n)) := gfe_wrong (.obj 9) ((exS).put pairNine) (by decide +kernel)
theorem tup_wrong3 : ¬L2 SetFeatureAt (fun n v => nine (setFeature n v)) := sfe_wrong (.obj 9) (.int 1) ((exS).put pairNine) (by decide +kernel)
theorem tup_wrong4 : ¬L1 GetPropertyAt (fun n => nine (getProperty n)) := gpr_wrong (.obj 9) [] ((exS).put pairNine) (by decide +kernel)
theorem tup_wrong5 : ¬L2 SetPropertyAt (fun n v => nine (setProperty n v)) := spr_wrong (.obj 9) ((exS).put pairNine) (by decide +kernel)
theorem tup_wrong6 : ¬L0 StartDocAt (nine startDoc) := no0 startDoc_iff [] (tell []) ((genS).put (pairNine ++ [(cs "self._encoding", .obj 9)])) (by decide +kernel)
theorem tup_wrong7 : ¬L1 EndElementAt (fun k => nine (endElement k)) := no1 endElement_iff (.obj 9) [] (tell []) ((genS).put pairNine) (by decide +kernel)
theorem tup_wrong8 : ¬L2 EndElementNSAt (fun k q => nine (endElementNS k q)) := no2 endElementNS_iff (named "u" "e") .none [] (tell [ob 9]) ((genS).put pairNine) (by decide +kernel)

/-! ### A list in ten others is told by dots, as reprlib does it -/
theorem dep_wrong1 : ¬L0 ParseStrAt (instead "s:1:2: [[[[[[[[[[5]]]]]]]]]]" "s:1:2: [[[[[[[...]]]]]]]" parseStr) :=
  no0 parseStr_iff [] (tell [.ok (st "s"), .ok (.int 1), .ok (.int 2)]) (have_ [("self._msg", nest 10)]) (by decide +kernel)
/-- For handler and expatreader: the version, where the repr of the name is that deep -/
theorem dep_wrong2 : ∀ x ∈ [("xml.sax.handler", "2.0beta"), ("xml.sax.expatreader", "0.20")], ¬L1 (ModuleAttrAt x.1 x.2) (fun n => if n = nest 10 then raise (noMember x.1 (cs "[[[[[[[...]]]]]]]")) else moduleAttr x.1 x.2 n) := fun x h =>
  no1 moduleAttr_iff (nest 10) [] (tell []) e0 ((by decide +kernel : ∀ x ∈ [("xml.sax.handler", "2.0beta"), ("xml.sax.expatreader", "0.20")],
    look [] ((if nest 10 = nest 10 then raise (noMember x.1 (cs "[[[[[[[...]]]]]]]")) else moduleAttr x.1 x.2 (nest 10) : M V) (tell []) e0) ≠ look [] (moduleAttr x.1 x.2 (nest 10) (tell []) e0)) x h)
def dots (m : M V) : M V := relog "call" (fun c => { c with args := c.args.map fun v => match v with | .str t => .str (t.takeWhile fun x => decide (x ≠ 53)) | v => v }) m
theorem dep_wrong3 : ¬StartLaw (fun n k a => dots (startElement n k a)) := sel_wrong (dictV [(nest 10, st "x")]) (genS) [] (by decide +kernel)
theorem dep_wrong4 : ¬StartNSLaw (fun n k q a => dots (startElementNS n k q a)) := sns_wrong oneName (nsS) [okN, .ok (st "p:e"), okN, okN, okN, .ok (nest 10), okN, okN] (by decide +kernel)
theorem dep_wrong5 : ¬L2 InstructionAt (fun t d => dots (instruction t d)) := no2 instruction_iff (st "t") (nest 10) [] (tell []) (genS) (by decide +kernel)

/-! ### Keys -/
/-- 5.0 does not find the key 5, alone or in a tuple. -/
theorem key_wrong1 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [five, st "a"] then noKey five else qname v) :=
  no1 qname_iff (Dt.tupleV [five, st "a"]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(.int 5, st "p")])]) (by decide +kernel)
theorem key_wrong2 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [Dt.tupleV [five], st "a"] then noKey (Dt.tupleV [five]) else qname v) :=
  no1 qname_iff (Dt.tupleV [Dt.tupleV [five], st "a"]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(Dt.tupleV [.int 5], st "p")])]) (by decide +kernel)
/-- 0.0 is a namespace. -/
theorem key_wrong3 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [Dt.Ut.fltV (F64.ofBits 0), st "a"] then return st "p:a" else qname v) :=
  no1 qname_iff (Dt.tupleV [Dt.Ut.fltV (F64.ofBits 0), st "a"]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(.int 0, st "p")])]) (by decide +kernel)
/-- 5.0 goes beside the key 5, and does not take its place; or it takes its place as a key too. -/
theorem key_wrong4 : ¬L2 StartPrefixAt (fun p u => do let r ← startPrefix p u; let _ ← writeTo (refV 0) (dictV [(.int 5, st "p"), (five, st "n")]); return r) :=
  no2 startPrefix_iff (st "n") five attrsX (tell []) ((genS).put [(cs "object 0", dictV [(.int 5, st "p")])]) (by decide +kernel)
theorem key_wrong5 : ¬L2 StartPrefixAt (fun p u => do let r ← startPrefix p u; let _ ← writeTo (refV 0) (dictV [(five, st "n")]); return r) :=
  no2 startPrefix_iff (st "n") five attrsX (tell []) ((genS).put [(cs "object 0", dictV [(.int 5, st "p")])]) (by decide +kernel)
/-- An entity key with the hash of a newline is not asked for its ==; and its True is not looked at. -/
def markS : S := e0.put [(hashSlot 9, st "\n"), (textSlot 9, st "x")]
theorem key_wrong6 : ¬EntLaw QuoteEAt (fun n d e => blind (hashSlot 9) (quoteA n d e)) := fun L =>
  no0 (At := QuoteEAt 5 (dictV [(.obj 9, st "y")]) (st "\n")) (m := quoteA 5 (st "\n") (some (dictV [(.obj 9, st "y")]))) quoteE_iff [] (tell [yes_]) markS (by decide +kernel) ((L (st "\n") (some (dictV [(.obj 9, st "y")])) _ (arg_iff.2 rfl)).1 5)
theorem key_wrong7 : ¬EntLaw QuoteEAt (fun n d e => instead "\"\n\"" "\"&#10;\"" (quoteA n d e)) := fun L =>
  no0 (At := QuoteEAt 5 (dictV [(.obj 9, st "y")]) (st "\n")) (m := quoteA 5 (st "\n") (some (dictV [(.obj 9, st "y")]))) quoteE_iff [] (tell [yes_]) markS (by decide +kernel) ((L (st "\n") (some (dictV [(.obj 9, st "y")])) _ (arg_iff.2 rfl)).1 5)

/-- The message for a float as the local name names a dict. -/
theorem key_wrong8 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [st "u", five] then raise (typeX (cs "can only concatenate str (not \"dict\") to str")) else qname v) :=
  no1 qname_iff (Dt.tupleV [st "u", five]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(st "u", st "p")])]) (by decide +kernel)
/-- The keys as `Dt.sameV` compares them, which knows no floats and does not look into a tuple: (True, 2) goes beside (1, 2) and does not take its place, del does not find it, and neither does pop, on which `_untagged_response` and `_get_tagged_response` of imaplib stand. -/
def oneTwo : V := Dt.tupleV [.int 1, .int 2]
def trueTwo : V := Dt.tupleV [.bool true, .int 2]
def oldStore (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | p :: l => if Dt.sameV p.1 k = true then (p.1, v) :: l else p :: oldStore k v l
def oldErase (k : V) : List (V × V) → List (V × V) | [] => [] | p :: l => if Dt.sameV p.1 k = true then l else p :: oldErase k l
theorem old_wrong1 : ¬∀ l k v, StoreAt id l k v (oldStore k v l) := fun L => absurd (store_iff.1 (L [(oneTwo, .none)] trueTwo (.int 7))) (by decide +kernel)
theorem old_wrong2 : ¬∀ l k, Erased id l k (oldErase k l) := fun L => absurd (erased_iff.1 (L [(oneTwo, .none)] trueTwo)) (by decide +kernel)
theorem old_wrong3 : ¬∀ l k, StoreAt id l k .none (oldStore k .none l) := fun L => absurd (store_iff.1 (L [(.int 5, st "a")] five)) (by decide +kernel)
def heldS : S := have_ [("self.untagged_responses", dictV [(oneTwo, st "x")])]
theorem old_wrong4 : ¬∀ t d n, L0 (UntaggedAt t d n) (if n = trueTwo then (return Dt.tupleV [t, V.list [.none]]) else untaggedResponse t d n) := fun L =>
  no0 (At := UntaggedAt (st "OK") .none trueTwo) untagged_iff ["self.untagged_responses"] (tell []) heldS (by decide +kernel) (L (st "OK") .none trueTwo)

/-! ### Codecs: only the first names are known, and u8 is not -/
def firstNames (f : V → M V) (v : V) : M V := do
  let e ← gen "_encoding"
  if e = st "u8" ∨ e = st "ISO 8859-1" then raise (builtinX "LookupError" [] (cs "unknown encoding")) else f v
theorem cod_wrong1 : ¬L1 CharactersAt (firstNames characters) := no1 characters_iff (bytesV [195, 169]) [] (tell []) ((genS).put [(cs "self._encoding", st "u8")]) (by decide +kernel)
theorem cod_wrong2 : ¬L1 WhitespaceAt (firstNames whitespace) := no1 whitespace_iff (bytesV [233]) [] (tell []) ((genS).put [(cs "self._encoding", st "ISO 8859-1")]) (by decide +kernel)
/-- latin.1 is no name, where iso8859.1 is one. -/
theorem cod_wrong3 : ¬L1 CharactersAt (fun v => do let e ← gen "_encoding"; if e = st "latin.1" then seen "self._encoding" (st "latin-1") (characters v) else characters v) :=
  no1 characters_iff (bytesV [233]) [] (tell []) ((genS).put [(cs "self._encoding", st "latin.1")]) (by decide +kernel)

/-! ### split() of the name gives a tuple: it is no list, or it counts as one in the text of the error -/
theorem spl_wrong1 : ¬L1 EndElNSAt (fun n => do let l ← splitL n; if l.1 = "tuple" then raise (typeX (cs "'tuple'")) else pass "ExpatParser" "_cont_handler" "endElementNS" [pairOf n l.2, .none]) :=
  no1 endElNS_iff (.obj 7) [] (tell [.ok (named "u" "e")]) (exS) (by decide +kernel)
def asList (m : M V) : M V := tryX m ["IndexError"] fun _ => raise (rangeX "list")
theorem spl_wrong2 : ¬StartNSLaw' (fun n k a => asList (startElNS n k a)) := fun L =>
  no0 (At := StartElNSAt 5 (st "e") (dictV [(.obj 7, st "v")])) (m := startElNS 5 (st "e") (dictV [(.obj 7, st "v")])) startElNS_iff [] (tell [.ok (Dt.tupleV [])]) (exS) (by decide +kernel) ((L (st "e") (dictV [(.obj 7, st "v")])).1 5)

/-! ### Floats, instances of subclasses of str with a __buffer__, and tuples of a subclass in one another -/
def zero : V := Dt.Ut.fltV (F64.ofBits 0)
/-- The nan object with the number i: its number stands above its 64 bits, and it is equal to itself only. -/
def nanV (i : Nat) : V := .dict (.cons (.meth (cs "float")) (.cons (.int (0x7ff8000000000000 + 2 ^ 64 * i)) .nil))
/-- 0.0 is content and a prefix. -/
theorem flt_wrong1 : ¬L1 CharactersAt (fun v => if v = zero then characters five else characters v) := cha_wrong zero [] (by decide +kernel)
theorem flt_wrong2 : ¬L1 WhitespaceAt (fun v => if v = zero then whitespace five else whitespace v) := whi_wrong zero [] (by decide +kernel)
theorem flt_wrong3 : ¬L1 QnameAt (fun v => do let d ← heldAs pairsOf (refV 0); if d = [(st "u", zero)] then raise floatStr else qname v) :=
  no1 qname_iff (named "u" "e") attrsX (tell []) ((genS).put [(cs "object 0", dictV [(st "u", zero)])]) (by decide +kernel)
/-- The start of a tag writes xmlns:0.0. -/
theorem flt_wrong4 : ¬StartNSLaw (fun n k q a => relog "call" (fun c => if c.args = [.obj 1, st " xmlns=\"u\""] then { c with args := [.obj 1, st " xmlns:0.0=\"u\""] } else c) (startElementNS n k q a)) :=
  sns_wrong oneName (genS false false [Dt.tupleV [zero, st "u"]]) [okN, .ok (st "p:e"), okN, okN, .ok (st "p:k"), okN, okN] (by decide +kernel)
/-- A float is named as a dict: a name of a tag, content, and data. -/
def asDict (m : M V) : M V := fun w s => match m w s with | (.error e, s) => (.error (if e.text = cs "can only concatenate str (not \"float\") to str" then typeX (cs "can only concatenate str (not \"dict\") to str") else
  if e.text = cs "'float' object has no attribute 'replace'" then attrX (dictV []) "replace" else if e.text = cs "decoding to str: need a bytes-like object, float found" then typeX (cs "decoding to str: need a bytes-like object, dict found") else e), s) | x => x
theorem flt_wrong5 : ¬StartLaw (fun n k a => asDict (startElement n k a)) := fun L =>
  no0 (At := StartElementAt 5 five oneAttr) (m := startElement 5 five oneAttr) startElement_iff attrsX (tell []) (genS) (by decide +kernel) ((L five oneAttr).1 5)
theorem flt_wrong6 : ¬L1 CharactersAt (fun v => asDict (characters v)) := cha_wrong five [] (by decide +kernel)
theorem flt_wrong7 : ¬L1 WhitespaceAt (fun v => asDict (whitespace v)) := whi_wrong five [] (by decide +kernel)
theorem flt_wrong8 : ¬EntLaw EscapeEAt (fun n d e => asDict (escapeA n d e)) := esc_wrong five none [] (by decide +kernel)
theorem flt_wrong9 : ¬EntLaw UnescapeEAt (fun n d e => asDict (unescapeA n d e)) := une_wrong five none [] (by decide +kernel)
theorem flt_wrong10 : ¬EntLaw QuoteEAt (fun n d e => asDict (quoteA n d e)) := quo_wrong five none [] (by decide +kernel)
theorem flt_wrong11 : ¬DictReplaceLaw (fun n t d => asDict (dictReplace n t d)) := dre_wrong five (ents [("a", "b")]) [] (by decide +kernel)
/-- A nan finds another one by its bits, or does not find itself. -/
theorem nan_wrong1 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [nanV 1, st "a"] then return st "p:a" else qname v) :=
  no1 qname_iff (Dt.tupleV [nanV 1, st "a"]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(nanV 0, st "p")])]) (by decide +kernel)
theorem nan_wrong2 : ¬L1 QnameAt (fun v => if v = Dt.tupleV [nanV 1, st "a"] then noKey (nanV 1) else qname v) :=
  no1 qname_iff (Dt.tupleV [nanV 1, st "a"]) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(nanV 1, st "p")])]) (by decide +kernel)
theorem nan_wrong3 : ¬L2 StartPrefixAt (fun p u => do let r ← startPrefix p u; let _ ← writeTo (refV 0) (dictV [(nanV 0, st "n")]); return r) :=
  no2 startPrefix_iff (st "n") (nanV 1) attrsX (tell []) ((genS).put [(cs "object 0", dictV [(nanV 0, st "p")])]) (by decide +kernel)
/-- Object 9 is an instance of a subclass of tuple with a member of a subclass of str, and is not found under ('u', 'a'). -/
def nestedS : S := (genS).put [(Dt.memberSlot 9, V.list [st "u", .obj 8]), (textSlot 8, st "a"), (cs "object 0", dictV [(Dt.tupleV [st "u", st "a"], st "p")])]
theorem sub_wrong1 : ¬L1 QnameAt (fun v => blind (textSlot 8) (qname v)) := no1 qname_iff (Dt.tupleV [.obj 9, st "a"]) attrsX (tell [yes_, no_, okN]) nestedS (by decide +kernel)
/-- One in another, with the inner one as an object that is equal to itself only -/
theorem sub_wrong2 : ¬L1 QnameAt (fun v => blind (Dt.memberSlot 8) (qname v)) :=
  no1 qname_iff (Dt.tupleV [.obj 9, st "a"]) attrsX (tell [yes_, no_, okN]) ((genS).put [(Dt.memberSlot 9, V.list [st "u", .obj 8]), (Dt.memberSlot 8, V.list [st "a"]), (cs "object 0", dictV [(Dt.tupleV [st "u", Dt.tupleV [st "a"]], st "p")])]) (by decide +kernel)
/-- Beside bytes every instance of a subclass of str is refused, one with a __buffer__ too. -/
def bufS : S := e0.put [(textSlot 9, st "a"), (bufferSlot 9, .bool true)]
theorem buf_wrong1 : ¬DictReplaceLaw (fun n t d => blind (bufferSlot 9) (dictReplace n t d)) := fun L =>
  no0 (At := DictReplaceAt 5 (bytesV [97]) (dictV [(.obj 9, bytesV [98])])) (m := dictReplace 5 (bytesV [97]) (dictV [(.obj 9, bytesV [98])])) dictReplace_iff [] (tell [.ok (bytesV [98])]) bufS (by decide +kernel) ((L (bytesV [97]) (dictV [(.obj 9, bytesV [98])])).1 5)
/-- Beside bytes one without a __buffer__ is asked, or taken by its text. -/
theorem buf_wrong2 : ¬DictReplaceLaw (fun n t d => seen "buffer of 9" (.bool true) (dictReplace n t d)) := fun L =>
  no0 (At := DictReplaceAt 5 (bytesV [97]) (dictV [(.obj 9, bytesV [98])])) (m := dictReplace 5 (bytesV [97]) (dictV [(.obj 9, bytesV [98])])) dictReplace_iff [] (tell [.ok (bytesV [98])]) (e0.put [(textSlot 9, st "a")]) (by decide +kernel) ((L (bytesV [97]) (dictV [(.obj 9, bytesV [98])])).1 5)

/-! ### What the replace of an object gives: a float or a container -/
/-- A TypeError has a text of its own. -/
def ownText (m : M V) : M V := tryX m ["TypeError"] fun _ => raise (typeX (cs "data must be a string"))
/-- Object 7 is replaced six times, and v is the last answer. -/
def six (v : V) : List A := [.ok (.obj 7), .ok (.obj 7), .ok (.obj 7), .ok (.obj 7), .ok (.obj 7), .ok v]
theorem ans_wrong1 : ¬EntLaw QuoteEAt (fun n d e => ownText (quoteA n d e)) := quo_wrong (.obj 7) none (six five) (by decide +kernel)
/-- A list or a dict as the last answer is refused. -/
def refused (m : M V) : M V := do let r ← m; if r = st "\"{}\"" ∨ r = st "\"[]\"" then raise (typeX (cs "data must be a string")) else return r
theorem ans_wrong2 : ¬EntLaw QuoteEAt (fun n d e => refused (quoteA n d e)) := quo_wrong (.obj 7) none (six (dictV [])) (by decide +kernel)
theorem ans_wrong3 : ¬EntLaw QuoteEAt (fun n d e => refused (quoteA n d e)) := quo_wrong (.obj 7) none (six V.nil) (by decide +kernel)
/-- The '"' in a list is not seen. -/
theorem ans_wrong4 : ¬EntLaw QuoteEAt (fun n d e => do let r ← quoteA n d e; if r = st "'['\"']'" then return st "\"['\"']\"" else return r) := quo_wrong (.obj 7) none (six (V.list [st "\""])) (by decide +kernel)
theorem ans_wrong5 : ¬StartLaw (fun n k a => ownText (startElement n k a)) := sel_wrong (dictV [(st "k", .obj 7)]) (genS) ([okN, okN] ++ six five) (by decide +kernel)
theorem ans_wrong6 : ¬StartLaw (fun n k a => relog "call" (fun c => if c.args = [.obj 1, st " k=\"{}\""] then { c with args := [.obj 1, st " k=\"\""] } else c) (startElement n k a)) := sel_wrong (dictV [(st "k", .obj 7)]) (genS) ([okN, okN] ++ six (dictV [])) (by decide +kernel)
/-- As the uri of a prefix -/
theorem ans_wrong7 : ¬StartNSLaw (fun n k q a => ownText (startElementNS n k q a)) := sns_wrong (dictV []) (genS false false [Dt.tupleV [st "p", .obj 7]]) ([okN, .ok (st "p:e"), okN] ++ six five) (by decide +kernel)
theorem ans_wrong8 : ¬StartNSLaw (fun n k q a => relog "call" (fun c => if c.args = [.obj 1, st " xmlns:p=\"{}\""] then { c with args := [.obj 1, st ""] } else c) (startElementNS n k q a)) := sns_wrong (dictV []) (genS false false [Dt.tupleV [st "p", .obj 7]]) ([okN, .ok (st "p:e"), okN] ++ six (dictV [])) (by decide +kernel)
/-- A float as a name has members that are asked. -/
theorem ans_wrong9 : ¬L1 QnameAt (fun v => if v = five then (do let u ← call "[]" [v, .int 0]; ifV u (call "[]" [v, .int 1, u]) (call "[]" [v, .int 1])) else qname v) :=
  no1 qname_iff five attrsX (tell [no_, .ok (st "a")]) (genS) (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
