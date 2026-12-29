import PyLean.TextLibs.Xr.Packet
import PyLean.TextLibs.Xr.UnmWrong

/-! The laws of getparser, dumps, loads and gzip for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

abbrev O := Option V
def GetparserLaw (p : O → O → M V) : Prop := ∀ d b d' b', Arg d (.bool false) d' → Arg b (.bool false) b' → ∀ w s, GetparserAt d' b' w s (p d b w s)
def getparserA (d b : O) : M V := getparser (d.getD (.bool false)) (b.getD (.bool false))
def DumpsGLaw (p : V → O → O → O → O → M V) : Prop := ∀ v mn mr e a mn' mr' e' a', Arg mn .none mn' → Arg mr .none mr' → Arg e .none e' → Arg a (.bool false) a' → ∀ w s, DumpsGAt v mn' mr' e' a' w s (p v mn mr e a w s)
def dumpsA (v : V) (mn mr e a : O) : M V := dumpsG v (mn.getD .none) (mr.getD .none) (e.getD .none) (a.getD (.bool false))
def LoadsLaw (p : V → O → O → M V) : Prop := ∀ v d b d' b', Arg d (.bool false) d' → Arg b (.bool false) b' → ∀ w s, LoadsAt v d' b' w s (p v d b w s)
def loadsA (v : V) (d b : O) : M V := loads v (d.getD (.bool false)) (b.getD (.bool false))
/-- A left out max_decode is 20 MiB. -/
def GzipDecodeLaw (p : V → O → M V) : Prop := ∀ v m m', Arg m (.int 20971520) m' → ∀ w s, GzipDecodeAt v m' w s (p v m w s)
def gzipDecodeA (v : V) (m : O) : M V := gzipDecode v (m.getD (.int 20971520))
def PacketHere : Prop := GetparserLaw getparserA ∧ DumpsGLaw dumpsA ∧ LoadsLaw loadsA
def GzipHere : Prop := L1 GzipEncodeAt gzipEncode ∧ GzipDecodeLaw gzipDecodeA ∧ L1 ResponseInitAt responseInit ∧ L0 ResponseCloseAt responseClose
theorem packetHere : PacketHere := ⟨fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact getparser_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact dumpsG_iff.2 rfl, fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact loads_iff.2 rfl⟩
theorem gzipHere : GzipHere := ⟨fun _ _ _ => gzipEncode_iff.2 rfl, fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact gzipDecode_iff.2 rfl, fun _ _ _ => responseInit_iff.2 rfl, fun _ _ => responseClose_iff.2 rfl⟩

/-! ### getparser and loads -/
def slowS : S := have_ [("client.FastParser", .none), ("client.FastUnmarshaller", .none)]
def fastS : S := have_ [("client.FastParser", .meth (cs "FP")), ("client.FastUnmarshaller", .meth (cs "FU"))]
def g2 : World := tell [ok (.obj 1), ok (.obj 2)]
theorem getparser_wrong {p : O → O → M V} (d b : O) (s) (h : look [] (p d b g2 s) ≠ look [] (getparserA d b g2 s)) : ¬GetparserLaw p := fun L => law_wrong (fun _ _ _ => getparser_iff) [] _ _ h (L d b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The answer is (target, parser). -/
theorem getparser_wrong1 : ¬GetparserLaw (fun d b => do let r ← getparserA d b; match tupleOf r with | some [x, y] => return Dt.tupleV [y, x] | _ => return r) := getparser_wrong none none slowS (by decide +kernel)
/-- use_builtin_types is lost. -/
theorem getparser_wrong2 : ¬GetparserLaw (fun d _ => getparserA d none) := getparser_wrong none (some (.bool true)) slowS (by decide +kernel)
theorem getparser_wrong3 : ¬GetparserLaw (fun d b => getparserA (some (d.getD (.bool true))) b) := getparser_wrong none none slowS (by decide +kernel)
/-- With fast classes use_datetime gives builtin bytes. -/
theorem getparser_wrong4 : ¬GetparserLaw (fun d b => getparserA d (if (b.getD (.bool false)).truth = true then b else d)) := getparser_wrong (some (.bool true)) none fastS (by decide +kernel)
/-- A FastParser alone counts for nothing. -/
theorem getparser_wrong5 : ¬GetparserLaw (fun d b => do ifV (← glob "FastUnmarshaller") (getparserA d b) (do let u ← call "Unmarshaller" [] [(cs "use_datetime", d.getD (.bool false)), (cs "use_builtin_types", b.getD (.bool false))]; return Dt.tupleV [← call "ExpatParser" [u], u])) :=
  getparser_wrong none none (have_ [("client.FastParser", .meth (cs "FP")), ("client.FastUnmarshaller", .none)]) (by decide +kernel)
def l6 : World := tell [ok (Dt.tupleV [.obj 1, .obj 2]), ok .none, ok .none, ok (Dt.tupleV [.int 1]), ok (st "m")]
theorem loads_wrong {p : V → O → O → M V} (d b : O) (h : look [] (p (st "x") d b l6 (have_ [])) ≠ look [] (loadsA (st "x") d b l6 (have_ []))) : ¬LoadsLaw p := fun L => law_wrong (fun _ _ _ => loads_iff) [] _ _ h (L _ d b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The parser is not closed, so that a cut off text is no error. -/
theorem loads_wrong1 : ¬LoadsLaw (fun v d b => do
    let (p, u) ← duoM (← call "getparser" [] [(cs "use_datetime", d.getD (.bool false)), (cs "use_builtin_types", b.getD (.bool false))])
    let _ ← method "feed" p [v]
    return Dt.tupleV [← method "close" u [], ← method "getmethodname" u []]) := loads_wrong none none (by decide +kernel)
theorem loads_wrong2 : ¬LoadsLaw (fun v _ b => loadsA v none b) := loads_wrong (some (.bool true)) none (by decide +kernel)
/-- Only the values, without the method name -/
theorem loads_wrong3 : ¬LoadsLaw (fun v d b => do let r ← loadsA v d b; match tupleOf r with | some [x, _] => return x | _ => return r) := loads_wrong none none (by decide +kernel)
theorem loads_wrong4 : ¬LoadsLaw (fun v d b => loadsA v d (some (b.getD (.bool true)))) := loads_wrong none none (by decide +kernel)

/-! ### dumps -/
def noFast : S := have_ [("client.FastMarshaller", .none)]
def m2 (d : V := st "D") : World := tell [ok (.obj 1), ok d]
def one1 : V := Dt.tupleV [.int 1]
theorem dumpsG_wrong {p : V → O → O → O → O → M V} (v : V) (mn mr e a : O) (w) (h : look [] (p v mn mr e a w noFast) ≠ look [] (dumpsA v mn mr e a w noFast)) : ¬DumpsGLaw p := fun L => law_wrong (fun _ _ _ => dumpsG_iff) [] _ _ h (L v mn mr e a _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- allow_none is lost. -/
theorem dumpsG_wrong1 : ¬DumpsGLaw (fun v mn mr e _ => dumpsA v mn mr e none) := dumpsG_wrong one1 none none none (some (.bool true)) m2 (by decide +kernel)
def unescaped (t : T) : V → V | .str u => .str (u.take 48 ++ (t ++ u.drop 49)) | r => r
/-- The method name is not escaped. -/
theorem dumpsG_wrong2 : ¬DumpsGLaw (fun v mn mr e a => match mn with
    | some (.str t) => do return unescaped t (← dumpsA v (some (st "x")) mr e a)
    | _ => dumpsA v mn mr e a) := dumpsG_wrong one1 (some (st "<")) none none none m2 (by decide +kernel)
/-- A response of two values is no error. -/
theorem dumpsG_wrong3 : ¬DumpsGLaw (fun v mn mr e a => packet v (mn.getD .none) (mr.getD .none) (e.getD .none) (a.getD (.bool false))) := dumpsG_wrong (Dt.tupleV [.int 1, .int 2]) none (some (.bool true)) none none m2 (by decide +kernel)
/-- A list counts as a tuple. -/
theorem dumpsG_wrong4 : ¬DumpsGLaw (fun v mn mr e a => dumpsA (if v = .nil then Dt.tupleV [] else v) mn mr e a) := dumpsG_wrong .nil none none none none m2 (by decide +kernel)
def named (v : V) (mn mr a : O) : M V := do
  let m ← call "Marshaller" [st "utf-8", a.getD (.bool false)]
  let d ← method "dumps" m [v]
  wrapped (cs "<?xml version='1.0' encoding='utf-8'?>\n") d (mn.getD .none) (mr.getD .none)
/-- The header names utf-8 too. -/
theorem dumpsG_wrong5 : ¬DumpsGLaw (fun v mn mr e a => if e = none then named v mn mr a else dumpsA v mn mr e a) := dumpsG_wrong one1 (some (st "m")) none none none m2 (by decide +kernel)
/-- A methodresponse goes before a method name. -/
theorem dumpsG_wrong6 : ¬DumpsGLaw (fun v mn mr e a => if (mr.getD .none).truth = true then dumpsA v none mr e a else dumpsA v mn mr e a) := dumpsG_wrong one1 (some (st "m")) (some (.bool true)) none none m2 (by decide +kernel)
/-- Without a method name and a methodresponse the answer has a header. -/
theorem dumpsG_wrong7 : ¬DumpsGLaw (fun v mn mr e a => dumpsA v mn (some (mr.getD (.bool true))) e a) := dumpsG_wrong one1 none none none none m2 (by decide +kernel)
/-- A Fault is a response only when this is asked. -/
theorem dumpsG_wrong8 : ¬DumpsGLaw (fun v mn mr e a => isA (tupleOf v).isSome v (Dt.tupleV [cls "tuple", cls "Fault"]) (isA false v (cls "Fault") (packet v (mn.getD .none) (mr.getD .none) (e.getD .none) (a.getD (.bool false))) (dumpsA v mn mr e a)) (dumpsA v mn mr e a)) :=
  dumpsG_wrong (.obj 5) none none none none (tell [ok (.bool true), ok (.bool true), ok (.obj 1), ok (st "D")]) (by decide +kernel)

/-! ### gzip -/
def gzS (l : List (String × V) := []) : S := have_ (("client.gzip", .meth (cs "gzip")) :: l)
def z6 (r : V) : World := tell [ok (.obj 1), ok (.obj 2), ok (.obj 2), ok r, ok .none, ok (bytesV (cs "z"))]
def zErr : World := tell [ok (.obj 1), ok (.obj 2), ok (.obj 2), (.error (builtinX "OSError" [] (cs "m"))), ok .none, ok (bytesV (cs "z"))]
theorem gzipEncode_wrong1 : ¬L1 GzipEncodeAt (fun v => do
    let f ← call "BytesIO" []
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "wb"), (cs "fileobj", f), (cs "compresslevel", .int 9)]
    let g ← call "__enter__" [it]
    let _ ← within it (method "write" g [v])
    method "getvalue" f []) := no1 gzipEncode_iff (st "a") [] (z6 .none) gzS (by decide +kernel)
/-- The value is read before the file is closed. -/
theorem gzipEncode_wrong2 : ¬L1 GzipEncodeAt (fun v => do
    let f ← call "BytesIO" []
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "wb"), (cs "fileobj", f), (cs "compresslevel", .int 1)]
    let g ← call "__enter__" [it]
    within it (do let _ ← method "write" g [v]; method "getvalue" f [])) := no1 gzipEncode_iff (st "a") [] (z6 .none) gzS (by decide +kernel)
/-- Without gzip the data goes back as it is. -/
theorem gzipEncode_wrong3 : ¬L1 GzipEncodeAt (fun v => do if (← glob "gzip") = .none then return v else gzipEncode v) := no1 gzipEncode_iff (st "a") [] (tell []) (have_ [("client.gzip", .none)]) (by decide +kernel)
/-- After an error in write the file is not closed. -/
theorem gzipEncode_wrong4 : ¬L1 GzipEncodeAt (fun v => do
    let f ← call "BytesIO" []
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "wb"), (cs "fileobj", f), (cs "compresslevel", .int 1)]
    let g ← call "__enter__" [it]
    let _ ← method "write" g [v]
    let _ ← call "__exit__" [it, .none]
    method "getvalue" f []) := no1 gzipEncode_iff (st "a") [] zErr gzS (by decide +kernel)
theorem gzipDecode_wrong {p : V → O → M V} (m : O) (w) (h : look [] (p (st "x") m w gzS) ≠ look [] (gzipDecodeA (st "x") m w gzS)) : ¬GzipDecodeLaw p := fun L => law_wrong (fun _ _ _ => gzipDecode_iff) [] _ _ h (L _ m _ (arg_iff.2 rfl) _ _)
theorem gzipDecode_wrong1 : ¬GzipDecodeLaw (fun v m => gzipDecodeA v (some (m.getD (.int (-1))))) := gzipDecode_wrong none (z6 (bytesV [])) (by decide +kernel)
/-- The error of the file goes on. -/
theorem gzipDecode_wrong2 : ¬GzipDecodeLaw (fun v m => tryX (gzipDecodeA v m) ["ValueError"] fun e => if e = valueX "invalid data" then raise (builtinX "OSError" [] (cs "m")) else raise e) := gzipDecode_wrong none zErr (by decide +kernel)
/-- Too much data is cut and no error. -/
theorem gzipDecode_wrong3 : ¬GzipDecodeLaw (fun v m => do
    let io ← call "BytesIO" [v]
    let it ← call "gzip.GzipFile" [] [(cs "mode", st "rb"), (cs "fileobj", io)]
    let g ← call "__enter__" [it]
    within it (tryX (readSome g (m.getD (.int 20971520))) ["OSError"] fun _ => raise (valueX "invalid data"))) := gzipDecode_wrong (some (.int 1)) (z6 (bytesV (cs "ab"))) (by decide +kernel)
/-- As many bytes as the limit are too many. -/
theorem gzipDecode_wrong4 : ¬GzipDecodeLaw (fun v m => do let r ← gzipDecodeA v m; if (rawOf r).map (fun t => V.int t.length) = m then raise (valueX "max gzipped payload length exceeded") else return r) := gzipDecode_wrong (some (.int 2)) (z6 (bytesV (cs "ab"))) (by decide +kernel)
/-- EOFError, the error for cut off data, is a ValueError too. -/
theorem gzipDecode_wrong5 : ¬GzipDecodeLaw (fun v m => tryX (gzipDecodeA v m) ["EOFError"] fun _ => raise (valueX "invalid data")) := gzipDecode_wrong none (tell [ok (.obj 1), ok (.obj 2), ok (.obj 2), (.error (builtinX "EOFError" [] (cs "m"))), ok .none]) (by decide +kernel)
def i3 : World := tell [ok (st "d"), ok (.obj 7), ok .none]
/-- The response itself is the file. -/
theorem responseInit_wrong1 : ¬L1 ResponseInitAt (fun r => do let _ ← putA "self.io" r; let _ ← call "gzip.GzipFile.__init__" [cls "self"] [(cs "mode", st "rb"), (cs "fileobj", r)]; return .none) := no1 responseInit_iff (.obj 5) ["self.io"] i3 gzS (by decide +kernel)
/-- self.io is not kept. -/
theorem responseInit_wrong2 : ¬L1 ResponseInitAt (fun r => do let io ← call "BytesIO" [← method "read" r []]; let _ ← call "gzip.GzipFile.__init__" [cls "self"] [(cs "mode", st "rb"), (cs "fileobj", io)]; return .none) := no1 responseInit_iff (.obj 5) ["self.io"] i3 gzS (by decide +kernel)
theorem responseInit_wrong3 : ¬L1 ResponseInitAt (fun r => do let io ← call "BytesIO" [← method "read" r []]; let _ ← putA "self.io" io; let _ ← call "gzip.GzipFile.__init__" [cls "self"] [(cs "fileobj", io)]; return .none) := no1 responseInit_iff (.obj 5) ["self.io"] i3 gzS (by decide +kernel)
theorem responseInit_wrong4 : ¬L1 ResponseInitAt (fun r => do if (← glob "gzip") = .none then return .none else responseInit r) := no1 responseInit_iff (.obj 5) ["self.io"] i3 (have_ [("client.gzip", .none)]) (by decide +kernel)
def cErr : World := tell [err, ok .none]
def ioS : S := gzS [("self.io", .obj 7)]
/-- After an error of the first close the second is not done. -/
theorem responseClose_wrong1 : ¬L0 ResponseCloseAt (do let _ ← superClose; let _ ← method "close" (← gz "self.io") []; return .none) := no0 responseClose_iff [] cErr ioS (by decide +kernel)
/-- The error of the first close is lost. -/
theorem responseClose_wrong2 : ¬L0 ResponseCloseAt (do let _ ← tryX superClose ["BaseException"] (fun _ => return .none); let _ ← method "close" (← gz "self.io") []; return .none) := no0 responseClose_iff [] cErr ioS (by decide +kernel)
theorem responseClose_wrong3 : ¬L0 ResponseCloseAt (do let _ ← superClose; return .none) := no0 responseClose_iff [] (tell [ok .none, ok .none]) ioS (by decide +kernel)
theorem responseClose_wrong4 : ¬L0 ResponseCloseAt (do let _ ← method "close" (← gz "self.io") []; let _ ← superClose; return .none) := no0 responseClose_iff [] (tell [ok .none, ok .none]) ioS (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
