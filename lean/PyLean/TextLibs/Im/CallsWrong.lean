import PyLean.TextLibs.Im.WireWrong
import PyLean.TextLibs.Im.Calls

/-! The laws of the commands of IMAP4 (Lib/imaplib.py:471-1106) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def attrsC : List String := ["the dict self.untagged_responses", "self.state", "self.literal", "self.untagged_responses", "self.is_readonly", "self.user", "self.password", "self.sock", "self._imaplib_file", "self._tls_established", "Commands"]
def okN : A := .ok .none
/-- The answer (typ, [x]) -/
def ok2 (t : String) : A := .ok (Dt.tupleV [st t, V.list [b8 "x"]])
/-! ### The commands that are one call -/
def checkLaw (p : M V) : Prop := ∀ w s, PlainAt (st "CHECK") [] w s (p w s)
theorem check_here : checkLaw check := fun _ _ => plain_iff.2 rfl
theorem checkC_wrong {p : M V} (l) (d : look [] (p  (tell l) e0) ≠ look [] (check  (tell l) e0)) : ¬checkLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L  _ _)
/-- Another command is sent. -/
theorem checkC_wrong1 : ¬checkLaw (plainC (st "NOOP") []) := checkC_wrong [ok2 "NO"] (by decide +kernel)
/-- Only the data are given back. -/
theorem checkC_wrong2 : ¬checkLaw ((do let (_, d) ← unpack2 (← plainC (st "CHECK") []); return d)) := checkC_wrong [ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem checkC_wrong3 : ¬checkLaw (tryX (plainC (st "CHECK") []) ["ValueError"] fun _ => return .none) := checkC_wrong [boom] (by decide +kernel)
def copyLaw (p : V → V → M V) : Prop := ∀ a b w s, PlainAt (st "COPY") [.by_ "self._sequence_set" a, .by_ "self._astring" b] w s (p a b w s)
theorem copy_here : copyLaw copy := fun _ _ _ _ => plain_iff.2 rfl
theorem copyC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (copy (.obj 1) (.obj 2) (tell l) e0)) : ¬copyLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- Another command is sent. -/
theorem copyC_wrong1 : ¬copyLaw (fun a b => plainC (st "MOVE") [.by_ "self._sequence_set" a, .by_ "self._astring" b]) := copyC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem copyC_wrong2 : ¬copyLaw (fun a b => plainC (st "COPY") [.by_ "self._sequence_set" a, .raw b]) := copyC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem copyC_wrong3 : ¬copyLaw (fun a _ => plainC (st "COPY") [.by_ "self._sequence_set" a]) := copyC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem copyC_wrong4 : ¬copyLaw (fun a b => plainC (st "COPY") [.by_ "self._astring" b, .by_ "self._sequence_set" a]) := copyC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem copyC_wrong5 : ¬copyLaw (fun a b => tryX (plainC (st "COPY") [.by_ "self._sequence_set" a, .by_ "self._astring" b]) ["ValueError"] fun _ => return .none) := copyC_wrong [okN, okN, boom] (by decide +kernel)
def createLaw (p : V → M V) : Prop := ∀ a w s, PlainAt (st "CREATE") [.by_ "self._astring" a] w s (p a w s)
theorem create_here : createLaw create := fun _ _ _ => plain_iff.2 rfl
theorem createC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (create (.obj 1) (tell l) e0)) : ¬createLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) _ _)
/-- Another command is sent. -/
theorem createC_wrong1 : ¬createLaw (fun a => plainC (st "SELECT") [.by_ "self._astring" a]) := createC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem createC_wrong2 : ¬createLaw (fun a => plainC (st "CREATE") [.raw a]) := createC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem createC_wrong3 : ¬createLaw (fun  _ => plainC (st "CREATE") []) := createC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem createC_wrong4 : ¬createLaw (fun a => tryX (plainC (st "CREATE") [.by_ "self._astring" a]) ["ValueError"] fun _ => return .none) := createC_wrong [okN, boom] (by decide +kernel)
def deleteLaw (p : V → M V) : Prop := ∀ a w s, PlainAt (st "DELETE") [.by_ "self._astring" a] w s (p a w s)
theorem delete_here : deleteLaw delete := fun _ _ _ => plain_iff.2 rfl
theorem deleteC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (delete (.obj 1) (tell l) e0)) : ¬deleteLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) _ _)
/-- Another command is sent. -/
theorem deleteC_wrong1 : ¬deleteLaw (fun a => plainC (st "EXPUNGE") [.by_ "self._astring" a]) := deleteC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem deleteC_wrong2 : ¬deleteLaw (fun a => plainC (st "DELETE") [.raw a]) := deleteC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem deleteC_wrong3 : ¬deleteLaw (fun  _ => plainC (st "DELETE") []) := deleteC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem deleteC_wrong4 : ¬deleteLaw (fun a => tryX (plainC (st "DELETE") [.by_ "self._astring" a]) ["ValueError"] fun _ => return .none) := deleteC_wrong [okN, boom] (by decide +kernel)
def deleteaclLaw (p : V → V → M V) : Prop := ∀ a b w s, PlainAt (st "DELETEACL") [.by_ "self._astring" a, .by_ "self._astring" b] w s (p a b w s)
theorem deleteacl_here : deleteaclLaw deleteacl := fun _ _ _ _ => plain_iff.2 rfl
theorem deleteaclC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (deleteacl (.obj 1) (.obj 2) (tell l) e0)) : ¬deleteaclLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- Another command is sent. -/
theorem deleteaclC_wrong1 : ¬deleteaclLaw (fun a b => plainC (st "DELETE") [.by_ "self._astring" a, .by_ "self._astring" b]) := deleteaclC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem deleteaclC_wrong2 : ¬deleteaclLaw (fun a b => plainC (st "DELETEACL") [.by_ "self._astring" a, .raw b]) := deleteaclC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem deleteaclC_wrong3 : ¬deleteaclLaw (fun a _ => plainC (st "DELETEACL") [.by_ "self._astring" a]) := deleteaclC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem deleteaclC_wrong4 : ¬deleteaclLaw (fun a b => plainC (st "DELETEACL") [.by_ "self._astring" b, .by_ "self._astring" a]) := deleteaclC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem deleteaclC_wrong5 : ¬deleteaclLaw (fun a b => tryX (plainC (st "DELETEACL") [.by_ "self._astring" a, .by_ "self._astring" b]) ["ValueError"] fun _ => return .none) := deleteaclC_wrong [okN, okN, boom] (by decide +kernel)
def proxyauthLaw (p : V → M V) : Prop := ∀ a w s, PlainAt (st "PROXYAUTH") [.by_ "self._astring" a] w s (p a w s)
theorem proxyauth_here : proxyauthLaw proxyauth := fun _ _ _ => plain_iff.2 rfl
theorem proxyauthC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (proxyauth (.obj 1) (tell l) e0)) : ¬proxyauthLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) _ _)
/-- Another command is sent. -/
theorem proxyauthC_wrong1 : ¬proxyauthLaw (fun a => plainC (st "LOGIN") [.by_ "self._astring" a]) := proxyauthC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem proxyauthC_wrong2 : ¬proxyauthLaw (fun a => plainC (st "PROXYAUTH") [.raw a]) := proxyauthC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem proxyauthC_wrong3 : ¬proxyauthLaw (fun  _ => plainC (st "PROXYAUTH") []) := proxyauthC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem proxyauthC_wrong4 : ¬proxyauthLaw (fun a => tryX (plainC (st "PROXYAUTH") [.by_ "self._astring" a]) ["ValueError"] fun _ => return .none) := proxyauthC_wrong [okN, boom] (by decide +kernel)
def renameLaw (p : V → V → M V) : Prop := ∀ a b w s, PlainAt (st "RENAME") [.by_ "self._astring" a, .by_ "self._astring" b] w s (p a b w s)
theorem rename_here : renameLaw rename := fun _ _ _ _ => plain_iff.2 rfl
theorem renameC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (rename (.obj 1) (.obj 2) (tell l) e0)) : ¬renameLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- Another command is sent. -/
theorem renameC_wrong1 : ¬renameLaw (fun a b => plainC (st "COPY") [.by_ "self._astring" a, .by_ "self._astring" b]) := renameC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem renameC_wrong2 : ¬renameLaw (fun a b => plainC (st "RENAME") [.by_ "self._astring" a, .raw b]) := renameC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem renameC_wrong3 : ¬renameLaw (fun a _ => plainC (st "RENAME") [.by_ "self._astring" a]) := renameC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem renameC_wrong4 : ¬renameLaw (fun a b => plainC (st "RENAME") [.by_ "self._astring" b, .by_ "self._astring" a]) := renameC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem renameC_wrong5 : ¬renameLaw (fun a b => tryX (plainC (st "RENAME") [.by_ "self._astring" a, .by_ "self._astring" b]) ["ValueError"] fun _ => return .none) := renameC_wrong [okN, okN, boom] (by decide +kernel)
def setaclLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, PlainAt (st "SETACL") [.by_ "self._astring" a, .by_ "self._astring" b, .by_ "self._astring" c] w s (p a b c w s)
theorem setacl_here : setaclLaw setacl := fun _ _ _ _ _ => plain_iff.2 rfl
theorem setaclC_wrong {p : V → V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (.obj 3) (tell l) e0) ≠ look [] (setacl (.obj 1) (.obj 2) (.obj 3) (tell l) e0)) : ¬setaclLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) (.obj 2) (.obj 3) _ _)
/-- Another command is sent. -/
theorem setaclC_wrong1 : ¬setaclLaw (fun a b c => plainC (st "GETACL") [.by_ "self._astring" a, .by_ "self._astring" b, .by_ "self._astring" c]) := setaclC_wrong [okN, okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem setaclC_wrong2 : ¬setaclLaw (fun a b c => plainC (st "SETACL") [.by_ "self._astring" a, .by_ "self._astring" b, .raw c]) := setaclC_wrong [okN, okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem setaclC_wrong3 : ¬setaclLaw (fun a b _ => plainC (st "SETACL") [.by_ "self._astring" a, .by_ "self._astring" b]) := setaclC_wrong [okN, okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem setaclC_wrong4 : ¬setaclLaw (fun a b c => plainC (st "SETACL") [.by_ "self._astring" b, .by_ "self._astring" a, .by_ "self._astring" c]) := setaclC_wrong [okN, okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem setaclC_wrong5 : ¬setaclLaw (fun a b c => tryX (plainC (st "SETACL") [.by_ "self._astring" a, .by_ "self._astring" b, .by_ "self._astring" c]) ["ValueError"] fun _ => return .none) := setaclC_wrong [okN, okN, okN, boom] (by decide +kernel)
def subscribeLaw (p : V → M V) : Prop := ∀ a w s, PlainAt (st "SUBSCRIBE") [.by_ "self._astring" a] w s (p a w s)
theorem subscribe_here : subscribeLaw subscribe := fun _ _ _ => plain_iff.2 rfl
theorem subscribeC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (subscribe (.obj 1) (tell l) e0)) : ¬subscribeLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) _ _)
/-- Another command is sent. -/
theorem subscribeC_wrong1 : ¬subscribeLaw (fun a => plainC (st "LSUB") [.by_ "self._astring" a]) := subscribeC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem subscribeC_wrong2 : ¬subscribeLaw (fun a => plainC (st "SUBSCRIBE") [.raw a]) := subscribeC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem subscribeC_wrong3 : ¬subscribeLaw (fun  _ => plainC (st "SUBSCRIBE") []) := subscribeC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem subscribeC_wrong4 : ¬subscribeLaw (fun a => tryX (plainC (st "SUBSCRIBE") [.by_ "self._astring" a]) ["ValueError"] fun _ => return .none) := subscribeC_wrong [okN, boom] (by decide +kernel)
def unsubscribeLaw (p : V → M V) : Prop := ∀ a w s, PlainAt (st "UNSUBSCRIBE") [.by_ "self._astring" a] w s (p a w s)
theorem unsubscribe_here : unsubscribeLaw unsubscribe := fun _ _ _ => plain_iff.2 rfl
theorem unsubscribeC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (unsubscribe (.obj 1) (tell l) e0)) : ¬unsubscribeLaw p := fun L => law_wrong (fun _ _ _ => plain_iff) [] _ _ d (L (.obj 1) _ _)
/-- Another command is sent. -/
theorem unsubscribeC_wrong1 : ¬unsubscribeLaw (fun a => plainC (st "SUBSCRIBE") [.by_ "self._astring" a]) := unsubscribeC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem unsubscribeC_wrong2 : ¬unsubscribeLaw (fun a => plainC (st "UNSUBSCRIBE") [.raw a]) := unsubscribeC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem unsubscribeC_wrong3 : ¬unsubscribeLaw (fun  _ => plainC (st "UNSUBSCRIBE") []) := unsubscribeC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem unsubscribeC_wrong4 : ¬unsubscribeLaw (fun a => tryX (plainC (st "UNSUBSCRIBE") [.by_ "self._astring" a]) ["ValueError"] fun _ => return .none) := unsubscribeC_wrong [okN, boom] (by decide +kernel)
/-! ### The commands whose answer is what was kept -/
def capabilityLaw (p : M V) : Prop := ∀ w s, KeptAt (st "CAPABILITY") [] (st "CAPABILITY") w s (p w s)
theorem capability_here : capabilityLaw capability := fun _ _ => kept_iff.2 rfl
theorem capabilityC_wrong {p : M V} (l) (d : look [] (p  (tell l) e0) ≠ look [] (capability  (tell l) e0)) : ¬capabilityLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L  _ _)
/-- The responses are looked for under another name. -/
theorem capabilityC_wrong1 : ¬capabilityLaw (keptC (st "CAPABILITY") [] (st "CAPABILITIES")) := capabilityC_wrong [ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem capabilityC_wrong2 : ¬capabilityLaw (plainC (st "CAPABILITY") []) := capabilityC_wrong [ok2 "NO"] (by decide +kernel)
/-- The type is OK, whatever came. -/
theorem capabilityC_wrong3 : ¬capabilityLaw ((do let (_, d) ← unpack2 (← plainC (st "CAPABILITY") []); call "self._untagged_response" [st "OK", d, st "CAPABILITY"])) := capabilityC_wrong [ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem capabilityC_wrong4 : ¬capabilityLaw (tryX (keptC (st "CAPABILITY") [] (st "CAPABILITY")) ["ValueError"] fun _ => return .none) := capabilityC_wrong [boom] (by decide +kernel)
def expungeLaw (p : M V) : Prop := ∀ w s, KeptAt (st "EXPUNGE") [] (st "EXPUNGE") w s (p w s)
theorem expunge_here : expungeLaw expunge := fun _ _ => kept_iff.2 rfl
theorem expungeC_wrong {p : M V} (l) (d : look [] (p  (tell l) e0) ≠ look [] (expunge  (tell l) e0)) : ¬expungeLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L  _ _)
/-- The responses are looked for under another name. -/
theorem expungeC_wrong1 : ¬expungeLaw (keptC (st "EXPUNGE") [] (st "FETCH")) := expungeC_wrong [ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem expungeC_wrong2 : ¬expungeLaw (plainC (st "EXPUNGE") []) := expungeC_wrong [ok2 "NO"] (by decide +kernel)
/-- The type is OK, whatever came. -/
theorem expungeC_wrong3 : ¬expungeLaw ((do let (_, d) ← unpack2 (← plainC (st "EXPUNGE") []); call "self._untagged_response" [st "OK", d, st "EXPUNGE"])) := expungeC_wrong [ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem expungeC_wrong4 : ¬expungeLaw (tryX (keptC (st "EXPUNGE") [] (st "EXPUNGE")) ["ValueError"] fun _ => return .none) := expungeC_wrong [boom] (by decide +kernel)
def namespaceLaw (p : M V) : Prop := ∀ w s, KeptAt (st "NAMESPACE") [] (st "NAMESPACE") w s (p w s)
theorem namespace_here : namespaceLaw namespace_ := fun _ _ => kept_iff.2 rfl
theorem namespaceC_wrong {p : M V} (l) (d : look [] (p  (tell l) e0) ≠ look [] (namespace_  (tell l) e0)) : ¬namespaceLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L  _ _)
/-- The responses are looked for under another name. -/
theorem namespaceC_wrong1 : ¬namespaceLaw (keptC (st "NAMESPACE") [] (st "NAME")) := namespaceC_wrong [ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem namespaceC_wrong2 : ¬namespaceLaw (plainC (st "NAMESPACE") []) := namespaceC_wrong [ok2 "NO"] (by decide +kernel)
/-- The type is OK, whatever came. -/
theorem namespaceC_wrong3 : ¬namespaceLaw ((do let (_, d) ← unpack2 (← plainC (st "NAMESPACE") []); call "self._untagged_response" [st "OK", d, st "NAMESPACE"])) := namespaceC_wrong [ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem namespaceC_wrong4 : ¬namespaceLaw (tryX (keptC (st "NAMESPACE") [] (st "NAMESPACE")) ["ValueError"] fun _ => return .none) := namespaceC_wrong [boom] (by decide +kernel)
def fetchLaw (p : V → V → M V) : Prop := ∀ a b w s, KeptAt (st "FETCH") [.by_ "self._sequence_set" a, .by_ "self._fetch_parts" b] (st "FETCH") w s (p a b w s)
theorem fetch_here : fetchLaw fetch := fun _ _ _ _ => kept_iff.2 rfl
theorem fetchC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (fetch (.obj 1) (.obj 2) (tell l) e0)) : ¬fetchLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- The responses are looked for under another name. -/
theorem fetchC_wrong1 : ¬fetchLaw (fun a b => keptC (st "FETCH") [.by_ "self._sequence_set" a, .by_ "self._fetch_parts" b] (st "BODY")) := fetchC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem fetchC_wrong2 : ¬fetchLaw (fun a b => plainC (st "FETCH") [.by_ "self._sequence_set" a, .by_ "self._fetch_parts" b]) := fetchC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem fetchC_wrong3 : ¬fetchLaw (fun a b => keptC (st "FETCH") [.by_ "self._sequence_set" a, .raw b] (st "FETCH")) := fetchC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem fetchC_wrong4 : ¬fetchLaw (fun a _ => keptC (st "FETCH") [.by_ "self._sequence_set" a] (st "FETCH")) := fetchC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem fetchC_wrong5 : ¬fetchLaw (fun a b => keptC (st "FETCH") [.by_ "self._fetch_parts" b, .by_ "self._sequence_set" a] (st "FETCH")) := fetchC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem fetchC_wrong6 : ¬fetchLaw (fun a b => tryX (keptC (st "FETCH") [.by_ "self._sequence_set" a, .by_ "self._fetch_parts" b] (st "FETCH")) ["ValueError"] fun _ => return .none) := fetchC_wrong [okN, okN, boom] (by decide +kernel)
def getaclLaw (p : V → M V) : Prop := ∀ a w s, KeptAt (st "GETACL") [.by_ "self._astring" a] (st "ACL") w s (p a w s)
theorem getacl_here : getaclLaw getacl := fun _ _ _ => kept_iff.2 rfl
theorem getaclC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (getacl (.obj 1) (tell l) e0)) : ¬getaclLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) _ _)
/-- The responses are looked for under another name. -/
theorem getaclC_wrong1 : ¬getaclLaw (fun a => keptC (st "GETACL") [.by_ "self._astring" a] (st "GETACL")) := getaclC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem getaclC_wrong2 : ¬getaclLaw (fun a => plainC (st "GETACL") [.by_ "self._astring" a]) := getaclC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem getaclC_wrong3 : ¬getaclLaw (fun a => keptC (st "GETACL") [.raw a] (st "ACL")) := getaclC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem getaclC_wrong4 : ¬getaclLaw (fun  _ => keptC (st "GETACL") [] (st "ACL")) := getaclC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem getaclC_wrong5 : ¬getaclLaw (fun a => tryX (keptC (st "GETACL") [.by_ "self._astring" a] (st "ACL")) ["ValueError"] fun _ => return .none) := getaclC_wrong [okN, boom] (by decide +kernel)
def getannotationLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, KeptAt (st "GETANNOTATION") [.by_ "self._astring" a, .raw b, .raw c] (st "ANNOTATION") w s (p a b c w s)
theorem getannotation_here : getannotationLaw getannotation := fun _ _ _ _ _ => kept_iff.2 rfl
theorem getannotationC_wrong {p : V → V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (.obj 3) (tell l) e0) ≠ look [] (getannotation (.obj 1) (.obj 2) (.obj 3) (tell l) e0)) : ¬getannotationLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) (.obj 2) (.obj 3) _ _)
/-- The responses are looked for under another name. -/
theorem getannotationC_wrong1 : ¬getannotationLaw (fun a b c => keptC (st "GETANNOTATION") [.by_ "self._astring" a, .raw b, .raw c] (st "GETANNOTATION")) := getannotationC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem getannotationC_wrong2 : ¬getannotationLaw (fun a b c => plainC (st "GETANNOTATION") [.by_ "self._astring" a, .raw b, .raw c]) := getannotationC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The first argument is sent as it stands. -/
theorem getannotationC_wrong3 : ¬getannotationLaw (fun a b c => keptC (st "GETANNOTATION") [.raw a, .raw b, .raw c] (st "ANNOTATION")) := getannotationC_wrong [okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem getannotationC_wrong4 : ¬getannotationLaw (fun a b _ => keptC (st "GETANNOTATION") [.by_ "self._astring" a, .raw b] (st "ANNOTATION")) := getannotationC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem getannotationC_wrong5 : ¬getannotationLaw (fun a b c => keptC (st "GETANNOTATION") [.raw b, .by_ "self._astring" a, .raw c] (st "ANNOTATION")) := getannotationC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem getannotationC_wrong6 : ¬getannotationLaw (fun a b c => tryX (keptC (st "GETANNOTATION") [.by_ "self._astring" a, .raw b, .raw c] (st "ANNOTATION")) ["ValueError"] fun _ => return .none) := getannotationC_wrong [okN, boom] (by decide +kernel)
def getquotaLaw (p : V → M V) : Prop := ∀ a w s, KeptAt (st "GETQUOTA") [.by_ "self._astring" a] (st "QUOTA") w s (p a w s)
theorem getquota_here : getquotaLaw getquota := fun _ _ _ => kept_iff.2 rfl
theorem getquotaC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (getquota (.obj 1) (tell l) e0)) : ¬getquotaLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) _ _)
/-- The responses are looked for under another name. -/
theorem getquotaC_wrong1 : ¬getquotaLaw (fun a => keptC (st "GETQUOTA") [.by_ "self._astring" a] (st "QUOTAROOT")) := getquotaC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem getquotaC_wrong2 : ¬getquotaLaw (fun a => plainC (st "GETQUOTA") [.by_ "self._astring" a]) := getquotaC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem getquotaC_wrong3 : ¬getquotaLaw (fun a => keptC (st "GETQUOTA") [.raw a] (st "QUOTA")) := getquotaC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem getquotaC_wrong4 : ¬getquotaLaw (fun  _ => keptC (st "GETQUOTA") [] (st "QUOTA")) := getquotaC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem getquotaC_wrong5 : ¬getquotaLaw (fun a => tryX (keptC (st "GETQUOTA") [.by_ "self._astring" a] (st "QUOTA")) ["ValueError"] fun _ => return .none) := getquotaC_wrong [okN, boom] (by decide +kernel)
def myrightsLaw (p : V → M V) : Prop := ∀ a w s, KeptAt (st "MYRIGHTS") [.by_ "self._astring" a] (st "MYRIGHTS") w s (p a w s)
theorem myrights_here : myrightsLaw myrights := fun _ _ _ => kept_iff.2 rfl
theorem myrightsC_wrong {p : V → M V} (l) (d : look [] (p (.obj 1) (tell l) e0) ≠ look [] (myrights (.obj 1) (tell l) e0)) : ¬myrightsLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) _ _)
/-- The responses are looked for under another name. -/
theorem myrightsC_wrong1 : ¬myrightsLaw (fun a => keptC (st "MYRIGHTS") [.by_ "self._astring" a] (st "RIGHTS")) := myrightsC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem myrightsC_wrong2 : ¬myrightsLaw (fun a => plainC (st "MYRIGHTS") [.by_ "self._astring" a]) := myrightsC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem myrightsC_wrong3 : ¬myrightsLaw (fun a => keptC (st "MYRIGHTS") [.raw a] (st "MYRIGHTS")) := myrightsC_wrong [okN] (by decide +kernel)
/-- The argument is left out. -/
theorem myrightsC_wrong4 : ¬myrightsLaw (fun  _ => keptC (st "MYRIGHTS") [] (st "MYRIGHTS")) := myrightsC_wrong [okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem myrightsC_wrong5 : ¬myrightsLaw (fun a => tryX (keptC (st "MYRIGHTS") [.by_ "self._astring" a] (st "MYRIGHTS")) ["ValueError"] fun _ => return .none) := myrightsC_wrong [okN, boom] (by decide +kernel)
def partialLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, KeptAt (st "PARTIAL") [.raw a, .raw b, .raw c, .raw d] (st "FETCH") w s (p a b c d w s)
theorem partial_here : partialLaw partial_ := fun _ _ _ _ _ _ => kept_iff.2 rfl
theorem partialC_wrong {p : V → V → V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (.obj 3) (.obj 4) (tell l) e0) ≠ look [] (partial_ (.obj 1) (.obj 2) (.obj 3) (.obj 4) (tell l) e0)) : ¬partialLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) (.obj 2) (.obj 3) (.obj 4) _ _)
/-- The responses are looked for under another name. -/
theorem partialC_wrong1 : ¬partialLaw (fun a b c d => keptC (st "PARTIAL") [.raw a, .raw b, .raw c, .raw d] (st "PARTIAL")) := partialC_wrong [ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem partialC_wrong2 : ¬partialLaw (fun a b c d => plainC (st "PARTIAL") [.raw a, .raw b, .raw c, .raw d]) := partialC_wrong [ok2 "NO"] (by decide +kernel)
/-- The last argument is left out. -/
theorem partialC_wrong3 : ¬partialLaw (fun a b c _ => keptC (st "PARTIAL") [.raw a, .raw b, .raw c] (st "FETCH")) := partialC_wrong [ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem partialC_wrong4 : ¬partialLaw (fun a b c d => keptC (st "PARTIAL") [.raw b, .raw a, .raw c, .raw d] (st "FETCH")) := partialC_wrong [ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem partialC_wrong5 : ¬partialLaw (fun a b c d => tryX (keptC (st "PARTIAL") [.raw a, .raw b, .raw c, .raw d] (st "FETCH")) ["ValueError"] fun _ => return .none) := partialC_wrong [boom] (by decide +kernel)
def setquotaLaw (p : V → V → M V) : Prop := ∀ a b w s, KeptAt (st "SETQUOTA") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "QUOTA") w s (p a b w s)
theorem setquota_here : setquotaLaw setquota := fun _ _ _ _ => kept_iff.2 rfl
theorem setquotaC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (setquota (.obj 1) (.obj 2) (tell l) e0)) : ¬setquotaLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- The responses are looked for under another name. -/
theorem setquotaC_wrong1 : ¬setquotaLaw (fun a b => keptC (st "SETQUOTA") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "SETQUOTA")) := setquotaC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem setquotaC_wrong2 : ¬setquotaLaw (fun a b => plainC (st "SETQUOTA") [.by_ "self._astring" a, .by_ "self._set_quote" b]) := setquotaC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem setquotaC_wrong3 : ¬setquotaLaw (fun a b => keptC (st "SETQUOTA") [.by_ "self._astring" a, .raw b] (st "QUOTA")) := setquotaC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem setquotaC_wrong4 : ¬setquotaLaw (fun a _ => keptC (st "SETQUOTA") [.by_ "self._astring" a] (st "QUOTA")) := setquotaC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem setquotaC_wrong5 : ¬setquotaLaw (fun a b => keptC (st "SETQUOTA") [.by_ "self._set_quote" b, .by_ "self._astring" a] (st "QUOTA")) := setquotaC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem setquotaC_wrong6 : ¬setquotaLaw (fun a b => tryX (keptC (st "SETQUOTA") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "QUOTA")) ["ValueError"] fun _ => return .none) := setquotaC_wrong [okN, okN, boom] (by decide +kernel)
def statusLaw (p : V → V → M V) : Prop := ∀ a b w s, KeptAt (st "STATUS") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "STATUS") w s (p a b w s)
theorem status_here : statusLaw status := fun _ _ _ _ => kept_iff.2 rfl
theorem statusC_wrong {p : V → V → M V} (l) (d : look [] (p (.obj 1) (.obj 2) (tell l) e0) ≠ look [] (status (.obj 1) (.obj 2) (tell l) e0)) : ¬statusLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ d (L (.obj 1) (.obj 2) _ _)
/-- The responses are looked for under another name. -/
theorem statusC_wrong1 : ¬statusLaw (fun a b => keptC (st "STATUS") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "FLAGS")) := statusC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The answer of the command is given back as it is. -/
theorem statusC_wrong2 : ¬statusLaw (fun a b => plainC (st "STATUS") [.by_ "self._astring" a, .by_ "self._set_quote" b]) := statusC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The last argument is sent as it stands. -/
theorem statusC_wrong3 : ¬statusLaw (fun a b => keptC (st "STATUS") [.by_ "self._astring" a, .raw b] (st "STATUS")) := statusC_wrong [okN, okN] (by decide +kernel)
/-- The last argument is left out. -/
theorem statusC_wrong4 : ¬statusLaw (fun a _ => keptC (st "STATUS") [.by_ "self._astring" a] (st "STATUS")) := statusC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- The first two arguments change places. -/
theorem statusC_wrong5 : ¬statusLaw (fun a b => keptC (st "STATUS") [.by_ "self._set_quote" b, .by_ "self._astring" a] (st "STATUS")) := statusC_wrong [okN, okN, ok2 "NO"] (by decide +kernel)
/-- An error is told as None. -/
theorem statusC_wrong6 : ¬statusLaw (fun a b => tryX (keptC (st "STATUS") [.by_ "self._astring" a, .by_ "self._set_quote" b] (st "STATUS")) ["ValueError"] fun _ => return .none) := statusC_wrong [okN, okN, boom] (by decide +kernel)
/-! ### noop, xatom, append -/
def noopLaw (p : M V) : Prop := ∀ (w s), NoopAt w s (p w s)
theorem noop_here : noopLaw noop := fun _ _ => noop_iff.2 rfl
theorem noopC_wrong {p : M V} (ws s) (hd : look attrsC (p (tell ws) s) ≠ look attrsC (noop (tell ws) s)) : ¬noopLaw p := fun L => law_wrong (fun _ _ _ => noop_iff) attrsC _ _ hd (L _ _)
/-- Nothing is told. -/
theorem noopC_wrong1 : ¬noopLaw (plainC (st "NOOP") []) := noopC_wrong [okN, ok2 "OK"] (loud 3 [("self.untagged_responses", dictS [])]) (by decide +kernel)
/-- The responses are told from debug 4 on. -/
theorem noopC_wrong2 : ¬noopLaw (seen "self.debug" (.int 2) noop) := noopC_wrong [okN, ok2 "OK"] (loud 3 [("self.untagged_responses", dictS [])]) (by decide +kernel)
/-- Another command is sent. -/
theorem noopC_wrong3 : ¬noopLaw (do let _ ← dbg 3 (do call "self._dump_ur" [← im "untagged_responses"]) (return .none); plainC (st "CHECK") []) := noopC_wrong [okN, ok2 "OK"] (loud 3 [("self.untagged_responses", dictS [])]) (by decide +kernel)
/-- An error of the dump is passed over. -/
theorem noopC_wrong4 : ¬noopLaw (tryX noop ["ValueError"] fun _ => plainC (st "NOOP") []) := noopC_wrong [boom] (loud 3 [("self.untagged_responses", dictS [])]) (by decide +kernel)
def xatomLaw (p : V → List V → M V) : Prop := ∀ (n : V) (l : List V) (w s), XatomAt n l w s (p n l w s)
theorem xatom_here : xatomLaw xatom := fun _ _ _ _ => xatom_iff.2 rfl
theorem xatomC_wrong {p : V → List V → M V} (n : V) (l : List V) (ws s) (hd : look attrsC (p n l (tell ws) s) ≠ look attrsC (xatom n l (tell ws) s)) : ¬xatomLaw p := fun L => law_wrong (fun _ _ _ => xatom_iff) attrsC _ _ hd (L n l _ _)
/-- The name is sent as it was given. -/
theorem xatomC_wrong1 : ¬xatomLaw (fun n l => do let _ ← xatom n []; plainC n (raws l)) := xatomC_wrong (st "foo") [] [ok2 "OK"] (cmdS []) (by decide +kernel)
/-- A new name is not kept. -/
theorem xatomC_wrong2 : ¬xatomLaw (fun n l => do plainC (← upperM n) (raws l)) := xatomC_wrong (st "foo") [] [ok2 "OK"] (cmdS []) (by decide +kernel)
/-- A new name is for the state AUTH. -/
theorem xatomC_wrong3 : ¬xatomLaw (fun n l => seen "self.state" (st "AUTH") (xatom n l)) := xatomC_wrong (st "foo") [] [ok2 "OK"] (cmdS [("self.state", st "SELECTED")]) (by decide +kernel)
/-- The states of a known name are changed. -/
theorem xatomC_wrong4 : ¬xatomLaw (fun n l => do let n ← upperM n; let _ ← putTable n (Dt.tupleV [← im "state"]); plainC n (raws l)) := xatomC_wrong (st "check") [] [ok2 "OK"] (cmdS []) (by decide +kernel)
/-- The arguments are left out. -/
theorem xatomC_wrong5 : ¬xatomLaw (fun n _ => xatom n []) := xatomC_wrong (st "noop") [.obj 1] [ok2 "OK"] (cmdS []) (by decide +kernel)
def appendLaw (p : V → V → V → V → M V) : Prop := ∀ (b : V) (f : V) (d : V) (m : V) (w s), AppendCAt b f d m w s (p b f d m w s)
theorem append_here : appendLaw append := fun _ _ _ _ _ _ => appendC_iff.2 rfl
theorem appendC_wrong {p : V → V → V → V → M V} (b : V) (f : V) (d : V) (m : V) (ws s) (hd : look attrsC (p b f d m (tell ws) s) ≠ look attrsC (append b f d m (tell ws) s)) : ¬appendLaw p := fun L => law_wrong (fun _ _ _ => appendC_iff) attrsC _ _ hd (L b f d m _ _)
/-- A false mailbox is another one. -/
theorem appendC_wrong1 : ¬appendLaw (fun b f d m => do let b ← ifV b (return b) (return st "Drafts"); append b f d m) := appendC_wrong .none .none .none (b8 "a") [okN] e0 (by decide +kernel)
/-- The ends of the lines stay. -/
theorem appendC_wrong2 : ¬appendLaw (fun b f d m => do let r ← append b f d m; set "self.literal" m; return r) := appendC_wrong .none .none .none (b8 "a\nb") [okN] e0 (by decide +kernel)
/-- A CR LF becomes two ends. -/
theorem appendC_wrong3 : ¬appendLaw (fun b f d m => do let r ← append b f d m; set "self.literal" (b8 "a\r\n\r\nb"); return r) := appendC_wrong .none .none .none (b8 "a\r\nb") [okN] e0 (by decide +kernel)
/-- The flags are sent as they are. -/
theorem appendC_wrong4 : ¬appendLaw (fun b f d m => do let r ← append b .none d m; relog "self._simple_command" (fun c => { c with args := c.args.set 2 f }) (return r)) := appendC_wrong .none (st "x") .none (b8 "a") [okS "(x)"] e0 (by decide +kernel)
/-- A false date is the time of now. -/
theorem appendC_wrong5 : ¬appendLaw (fun b f _ m => append b f (.int 1) m) := appendC_wrong .none .none .none (b8 "a") [okN] e0 (by decide +kernel)
/-- A text as the message is taken. -/
theorem appendC_wrong6 : ¬appendLaw (fun b f d m => append b f d (match m with | .str t => bytesV t | m => m)) := appendC_wrong .none .none .none (st "a") [okN] e0 (by decide +kernel)
/-! ### More commands with what was kept -/
def boxLaw (name : String) (p : O → O → M V) : Prop := ∀ d q d' q', Arg d (st "") d' → Arg q (st "*") q' → ∀ w s, KeptAt (st name) [.by_ "self._astring" d', .by_ "self._list_mailbox" q'] (st name) w s (p d q w s)
theorem box_here (n : String) : boxLaw n (boxesA n) := fun _ _ _ _ h k _ _ => by rw [arg_iff.1 h, arg_iff.1 k]; exact kept_iff.2 rfl
theorem boxC_wrong {n p} (d q l) (h : look [] (p d q (tell l) e0) ≠ look [] (boxesA n d q (tell l) e0)) : ¬boxLaw n p := fun L => law_wrong (fun _ _ _ => kept_iff) [] _ _ h (L d q _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- Without a pattern only one level is asked for. -/
theorem listC_wrong1 : ¬boxLaw "LIST" (fun d q => boxesA "LIST" d (some (dflt q (st "%")))) := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The other command of the two is sent. -/
theorem listC_wrong2 : ¬boxLaw "LIST" (boxesA "LSUB") := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The pattern is quoted like the directory. -/
theorem listC_wrong3 : ¬boxLaw "LIST" (fun d q => keptC (st "LIST") [.by_ "self._astring" (dflt d (st "")), .by_ "self._astring" (dflt q (st "*"))] (st "LIST")) := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The directory is left out. -/
theorem listC_wrong4 : ¬boxLaw "LIST" (fun _ q => boxesA "LIST" none q) := boxC_wrong (some (st "a")) none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- Without a pattern only one level is asked for. -/
theorem lsubC_wrong1 : ¬boxLaw "LSUB" (fun d q => boxesA "LSUB" d (some (dflt q (st "%")))) := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The other command of the two is sent. -/
theorem lsubC_wrong2 : ¬boxLaw "LSUB" (boxesA "LIST") := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The pattern is quoted like the directory. -/
theorem lsubC_wrong3 : ¬boxLaw "LSUB" (fun d q => keptC (st "LSUB") [.by_ "self._astring" (dflt d (st "")), .by_ "self._astring" (dflt q (st "*"))] (st "LSUB")) := boxC_wrong none none [okN, okN, ok2 "OK"] (by decide +kernel)
/-- The directory is left out. -/
theorem lsubC_wrong4 : ¬boxLaw "LSUB" (fun _ q => boxesA "LSUB" none q) := boxC_wrong (some (st "a")) none [okN, okN, ok2 "OK"] (by decide +kernel)
def setannotationLaw (p : V → List V → M V) : Prop := ∀ (b : V) (l : List V) (w s), (fun b l => KeptAt (st "SETANNOTATION") (.by_ "self._astring" b :: raws l) (st "ANNOTATION")) b l w s (p b l w s)
theorem setannotation_here : setannotationLaw setannotation := fun _ _ _ _ => kept_iff.2 rfl
theorem setannotationC_wrong {p : V → List V → M V} (b : V) (l : List V) (ws s) (hd : look attrsC (p b l (tell ws) s) ≠ look attrsC (setannotation b l (tell ws) s)) : ¬setannotationLaw p := fun L => law_wrong (fun _ _ _ => kept_iff) attrsC _ _ hd (L b l _ _)
/-- The responses are looked for under another name. -/
theorem setannotationC_wrong1 : ¬setannotationLaw (fun b l => keptC (st "SETANNOTATION") (.by_ "self._astring" b :: raws l) (st "SETANNOTATION")) := setannotationC_wrong (.obj 1) [.obj 2] [okN, ok2 "NO"] e0 (by decide +kernel)
/-- Only the first annotation is sent. -/
theorem setannotationC_wrong2 : ¬setannotationLaw (fun b l => setannotation b (l.take 1)) := setannotationC_wrong (.obj 1) [.obj 2, .obj 3] [okN, ok2 "NO"] e0 (by decide +kernel)
/-- The mailbox is sent as it stands. -/
theorem setannotationC_wrong3 : ¬setannotationLaw (fun b l => keptC (st "SETANNOTATION") (raws (b :: l)) (st "ANNOTATION")) := setannotationC_wrong (.obj 1) [] [okN] e0 (by decide +kernel)
/-- An error is told as None. -/
theorem setannotationC_wrong4 : ¬setannotationLaw (fun b l => tryX (setannotation b l) ["ValueError"] fun _ => return .none) := setannotationC_wrong (.obj 1) [] [okN, boom] e0 (by decide +kernel)
def storeLaw (p : V → V → V → M V) : Prop := ∀ (i : V) (c : V) (f : V) (w s), StoreCAt i c f w s (p i c f w s)
theorem store_here : storeLaw store_ := fun _ _ _ _ _ => storeC_iff.2 rfl
theorem storeC_wrong {p : V → V → V → M V} (i : V) (c : V) (f : V) (ws s) (hd : look attrsC (p i c f (tell ws) s) ≠ look attrsC (store_ i c f (tell ws) s)) : ¬storeLaw p := fun L => law_wrong (fun _ _ _ => storeC_iff) attrsC _ _ hd (L i c f _ _)
/-- The set of messages is looked at first. -/
theorem storeC_wrong1 : ¬storeLaw (fun i c f => keptC (st "STORE") [.by_ "self._sequence_set" i, .raw c, .by_ "self._set_quote" f] (st "FETCH")) := storeC_wrong (.obj 1) (.obj 2) (.obj 3) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- The responses are looked for under STORE. -/
theorem storeC_wrong2 : ¬storeLaw (fun i c f => do let f ← call "self._set_quote" [f]; keptC (st "STORE") [.by_ "self._sequence_set" i, .raw c, .raw f] (st "STORE")) := storeC_wrong (.obj 1) (.obj 2) (.obj 3) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- The flags are sent as they stand. -/
theorem storeC_wrong3 : ¬storeLaw (fun i c f => do let _ ← call "self._set_quote" [f]; keptC (st "STORE") [.by_ "self._sequence_set" i, .raw c, .raw f] (st "FETCH")) := storeC_wrong (.obj 1) (.obj 2) (.obj 3) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- Always +FLAGS -/
theorem storeC_wrong4 : ¬storeLaw (fun i _ f => store_ i (st "+FLAGS") f) := storeC_wrong (.obj 1) (.obj 2) (.obj 3) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- An error of the flags is passed over. -/
theorem storeC_wrong5 : ¬storeLaw (fun i c f => tryX (store_ i c f) ["ValueError"] fun _ => return .none) := storeC_wrong (.obj 1) (.obj 2) (.obj 3) [boom] e0 (by decide +kernel)
def sortLaw (p : V → V → List V → M V) : Prop := ∀ (c : V) (e : V) (l : List V) (w s), SortAt c e l w s (p c e l w s)
theorem sort_here : sortLaw sort := fun _ _ _ _ _ => sort_iff.2 rfl
theorem sortC_wrong {p : V → V → List V → M V} (c : V) (e : V) (l : List V) (ws s) (hd : look attrsC (p c e l (tell ws) s) ≠ look attrsC (sort c e l (tell ws) s)) : ¬sortLaw p := fun L => law_wrong (fun _ _ _ => sort_iff) attrsC _ _ hd (L c e l _ _)
/-- The charset is made ready first. -/
theorem sortC_wrong1 : ¬sortLaw (fun c e l => do let e ← charsetM e; let c ← call "self._set_quote" [c]; keptC (st "SORT") (.raw c :: .raw e :: raws l) (st "SORT")) := sortC_wrong (.obj 1) (.obj 2) [] [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- A charset None is quoted too. -/
theorem sortC_wrong2 : ¬sortLaw (fun c e l => do let c ← call "self._set_quote" [c]; let e ← call "self._astring" [e]; keptC (st "SORT") (.raw c :: .raw e :: raws l) (st "SORT")) := sortC_wrong (.obj 1) .none [] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- The criteria of the search are left out. -/
theorem sortC_wrong3 : ¬sortLaw (fun c e _ => sort c e []) := sortC_wrong (.obj 1) .none [.obj 2] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- The responses are looked for under SEARCH. -/
theorem sortC_wrong4 : ¬sortLaw (fun c e l => do let c ← call "self._set_quote" [c]; let e ← charsetM e; keptC (st "SORT") (.raw c :: .raw e :: raws l) (st "SEARCH")) := sortC_wrong (.obj 1) .none [] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- An error of the charset is passed over. -/
theorem sortC_wrong5 : ¬sortLaw (fun c e l => tryX (sort c e l) ["ValueError"] fun _ => return .none) := sortC_wrong (.obj 1) (.obj 2) [] [okN, boom] e0 (by decide +kernel)
def threadLaw (p : V → V → List V → M V) : Prop := ∀ (c : V) (e : V) (l : List V) (w s), ThreadAt c e l w s (p c e l w s)
theorem thread_here : threadLaw thread := fun _ _ _ _ _ => thread_iff.2 rfl
theorem threadC_wrong {p : V → V → List V → M V} (c : V) (e : V) (l : List V) (ws s) (hd : look attrsC (p c e l (tell ws) s) ≠ look attrsC (thread c e l (tell ws) s)) : ¬threadLaw p := fun L => law_wrong (fun _ _ _ => thread_iff) attrsC _ _ hd (L c e l _ _)
/-- The algorithm is made ready first. -/
theorem threadC_wrong1 : ¬threadLaw (fun c e l => do let c ← call "self._atom" [c]; let e ← charsetM e; keptC (st "THREAD") (.raw c :: .raw e :: raws l) (st "THREAD")) := threadC_wrong (.obj 1) (.obj 2) [] [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- The algorithm is put in parentheses, as the criteria of sort. -/
theorem threadC_wrong2 : ¬threadLaw (fun c e l => do let e ← charsetM e; keptC (st "THREAD") (.by_ "self._set_quote" c :: .raw e :: raws l) (st "THREAD")) := threadC_wrong (.obj 1) .none [] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- The criteria of the search are left out. -/
theorem threadC_wrong3 : ¬threadLaw (fun c e _ => thread c e []) := threadC_wrong (.obj 1) .none [.obj 2] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- A missing charset is UTF-8. -/
theorem threadC_wrong4 : ¬threadLaw (fun c e l => thread c (if e = .none then st "UTF-8" else e) l) := threadC_wrong (.obj 1) .none [] [okN, ok2 "OK"] e0 (by decide +kernel)
/-- An error of the charset is passed over. -/
theorem threadC_wrong5 : ¬threadLaw (fun c e l => tryX (thread c e l) ["ValueError"] fun _ => return .none) := threadC_wrong (.obj 1) (.obj 2) [] [boom] e0 (by decide +kernel)
def searchLaw (p : V → List V → M V) : Prop := ∀ (c : V) (l : List V) (w s), SearchAt c l w s (p c l w s)
theorem search_here : searchLaw search := fun _ _ _ _ => search_iff.2 rfl
theorem searchC_wrong {p : V → List V → M V} (c : V) (l : List V) (ws s) (hd : look attrsC (p c l (tell ws) s) ≠ look attrsC (search c l (tell ws) s)) : ¬searchLaw p := fun L => law_wrong (fun _ _ _ => search_iff) attrsC _ _ hd (L c l _ _)
/-- The word CHARSET is left out. -/
theorem searchC_wrong1 : ¬searchLaw (fun c l => if c = .none then search c l else keptC (st "SEARCH") (.by_ "self._astring" c :: raws l) (st "SEARCH")) := searchC_wrong (.obj 1) [] [okN, ok2 "OK"] (quiet [("self.utf8_enabled", .bool false)]) (by decide +kernel)
/-- A charset is sent in UTF8 mode too. -/
theorem searchC_wrong2 : ¬searchLaw (fun c l => seen "self.utf8_enabled" (.bool false) (search c l)) := searchC_wrong (.obj 1) [] [okN, ok2 "OK"] (quiet [("self.utf8_enabled", .bool true)]) (by decide +kernel)
/-- UTF8 mode refuses every search. -/
theorem searchC_wrong3 : ¬searchLaw (fun c l => do ifV (← im "utf8_enabled") (raise (errX (cs "Non-None charset not valid in UTF8 mode"))) (search c l)) := searchC_wrong .none [] [ok2 "OK"] (quiet [("self.utf8_enabled", .bool true)]) (by decide +kernel)
/-- A false charset is as good as None. -/
theorem searchC_wrong4 : ¬searchLaw (fun c l => ifV c (search c l) (search .none l)) := searchC_wrong (st "") [] [okN, ok2 "OK"] (quiet [("self.utf8_enabled", .bool false)]) (by decide +kernel)
/-- Only the first criterion is sent. -/
theorem searchC_wrong5 : ¬searchLaw (fun c l => search c (l.take 1)) := searchC_wrong .none [.obj 1, .obj 2] [ok2 "OK"] (quiet [("self.utf8_enabled", .bool false)]) (by decide +kernel)
def getquotarootLaw (p : V → M V) : Prop := ∀ (b : V) (w s), QuotarootAt b w s (p b w s)
theorem getquotaroot_here : getquotarootLaw getquotaroot := fun _ _ _ => quotaroot_iff.2 rfl
theorem getquotarootC_wrong {p : V → M V} (b : V) (ws s) (hd : look attrsC (p b (tell ws) s) ≠ look attrsC (getquotaroot b (tell ws) s)) : ¬getquotarootLaw p := fun L => law_wrong (fun _ _ _ => quotaroot_iff) attrsC _ _ hd (L b _ _)
/-- The quota comes before the root. -/
theorem getquotarootC_wrong1 : ¬getquotarootLaw (fun b => do let (t, l) ← unpack2 (← getquotaroot b); let (r, q) ← unpack2 l; return Dt.tupleV [t, V.list [q, r]]) := getquotarootC_wrong (.obj 1) [okN, ok2 "OK", ok2 "NO", .ok (Dt.tupleV [st "BAD", .obj 9])] e0 (by decide +kernel)
/-- Three members of one tuple -/
theorem getquotarootC_wrong2 : ¬getquotarootLaw (fun b => do let (t, l) ← unpack2 (← getquotaroot b); let (r, q) ← unpack2 l; return Dt.tupleV [t, r, q]) := getquotarootC_wrong (.obj 1) [okN, ok2 "OK", ok2 "NO", .ok (Dt.tupleV [st "BAD", .obj 9])] e0 (by decide +kernel)
/-- The type of the command is used for both. -/
theorem getquotarootC_wrong3 : ¬getquotarootLaw (fun b => relog "self._untagged_response" (fun c => { c with args := c.args.set 0 (st "OK") }) (getquotaroot b)) := getquotarootC_wrong (.obj 1) [okN, ok2 "OK", ok2 "NO", .ok (Dt.tupleV [st "BAD", .obj 9])] e0 (by decide +kernel)
/-- The mailbox is sent as it stands. -/
theorem getquotarootC_wrong4 : ¬getquotarootLaw (fun b => do let _ ← plainC (st "GETQUOTAROOT") [.raw b]; return .none) := getquotarootC_wrong (.obj 1) [okN, ok2 "OK", ok2 "NO", .ok (Dt.tupleV [st "BAD", .obj 9])] e0 (by decide +kernel)
/-- A second answer without two members gives an empty root. -/
theorem getquotarootC_wrong5 : ¬getquotarootLaw (fun b => tryX (getquotaroot b) ["TypeError"] fun _ => return Dt.tupleV [st "OK", V.list []]) := getquotarootC_wrong (.obj 1) [okN, ok2 "OK", ok2 "OK", okN] e0 (by decide +kernel)
def recentLaw (p : M V) : Prop := ∀ (w s), RecentAt w s (p w s)
theorem recent_here : recentLaw recent := fun _ _ => recent_iff.2 rfl
theorem recentC_wrong {p : M V} (ws s) (hd : look attrsC (p (tell ws) s) ≠ look attrsC (recent (tell ws) s)) : ¬recentLaw p := fun L => law_wrong (fun _ _ _ => recent_iff) attrsC _ _ hd (L _ _)
/-- Nothing is asked of the server. -/
theorem recentC_wrong1 : ¬recentLaw (do call "self._untagged_response" [st "OK", V.list [.none], st "RECENT"]) := recentC_wrong [.ok (Dt.tupleV [st "OK", V.list [.none]]), ok2 "NO"] e0 (by decide +kernel)
/-- The answer of noop is given back. -/
theorem recentC_wrong2 : ¬recentLaw (do let (t, d) ← unpack2 (← call "self._untagged_response" [st "OK", V.list [.none], st "RECENT"]); ifV (← lastItem d) (return Dt.tupleV [t, d]) (call "self.noop")) := recentC_wrong [.ok (Dt.tupleV [st "OK", V.list [.none]]), ok2 "NO"] e0 (by decide +kernel)
/-- The first member is looked at. -/
theorem recentC_wrong3 : ¬recentLaw (do let (t, d) ← unpack2 (← call "self._untagged_response" [st "OK", V.list [.none], st "RECENT"]); ifV (← itemOf d (.int 0)) (return Dt.tupleV [t, d]) (do keep (← call "self.noop") (st "RECENT"))) := recentC_wrong [.ok (Dt.tupleV [st "OK", V.list [.none, .int 1]]), ok2 "OK"] e0 (by decide +kernel)
/-- The server is always asked. -/
theorem recentC_wrong4 : ¬recentLaw (do let _ ← call "self._untagged_response" [st "OK", V.list [.none], st "RECENT"]; keep (← call "self.noop") (st "RECENT")) := recentC_wrong [ok2 "OK", ok2 "OK"] e0 (by decide +kernel)
/-- An empty list is no error. -/
theorem recentC_wrong5 : ¬recentLaw (tryX recent ["IndexError"] fun _ => do keep (← call "self.noop") (st "RECENT")) := recentC_wrong [.ok (Dt.tupleV [st "OK", V.list []]), ok2 "OK"] e0 (by decide +kernel)
def responseLaw (p : V → M V) : Prop := ∀ (c : V) (w s), ResponseCAt c w s (p c w s)
theorem response_here : responseLaw response := fun _ _ _ => responseC_iff.2 rfl
theorem responseC_wrong {p : V → M V} (c : V) (ws s) (hd : look attrsC (p c (tell ws) s) ≠ look attrsC (response c (tell ws) s)) : ¬responseLaw p := fun L => law_wrong (fun _ _ _ => responseC_iff) attrsC _ _ hd (L c _ _)
/-- The code is looked for as it stands. -/
theorem responseC_wrong1 : ¬responseLaw (fun c => call "self._untagged_response" [c, V.list [.none], c]) := responseC_wrong (st "flags") [okN] e0 (by decide +kernel)
/-- The type is in capitals too. -/
theorem responseC_wrong2 : ¬responseLaw (fun c => do response (← upperM c)) := responseC_wrong (st "flags") [okN] e0 (by decide +kernel)
/-- Without a response the list is empty. -/
theorem responseC_wrong3 : ¬responseLaw (fun c => do call "self._untagged_response" [c, V.list [], ← upperM c]) := responseC_wrong (st "flags") [okN] e0 (by decide +kernel)
/-- Bytes are taken as a text. -/
theorem responseC_wrong4 : ¬responseLaw (fun c => tryX (response c) ["ValueError"] fun _ => return .none) := responseC_wrong (st "flags") [boom] e0 (by decide +kernel)
/-! ### Login and logout -/
def loginLaw (p : V → V → M V) : Prop := ∀ (u : V) (k : V) (w s), LoginAt u k w s (p u k w s)
theorem login_here : loginLaw login := fun _ _ _ _ => login_iff.2 rfl
theorem loginC_wrong {p : V → V → M V} (u : V) (k : V) (ws s) (hd : look attrsC (p u k (tell ws) s) ≠ look attrsC (login u k (tell ws) s)) : ¬loginLaw p := fun L => law_wrong (fun _ _ _ => login_iff) attrsC _ _ hd (L u k _ _)
/-- The password is sent like the user, so with no quotes when it needs none. -/
theorem loginC_wrong1 : ¬loginLaw (fun u p => do entered (← plainC (st "LOGIN") [.by_ "self._astring" u, .by_ "self._astring" p]) "UTF-8") := loginC_wrong (.obj 1) (.obj 2) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- The state stays. -/
theorem loginC_wrong2 : ¬loginLaw (fun u p => do let s ← im "state"; let r ← login u p; set "self.state" s; return r) := loginC_wrong (.obj 1) (.obj 2) [okN, okN, ok2 "OK"] (quiet [("self.state", st "NONAUTH")]) (by decide +kernel)
/-- An answer that is not OK is given back. -/
theorem loginC_wrong3 : ¬loginLaw (fun u p => tryX (login u p) ["error"] fun _ => return .none) := loginC_wrong (.obj 1) (.obj 2) [okN, okN, .ok (Dt.tupleV [st "NO", V.list [b8 "x", b8 "y"]])] e0 (by decide +kernel)
/-- The first line is told. -/
theorem loginC_wrong4 : ¬loginLaw (fun u p => tryX (login u p) ["error"] fun _ => raise (errX (cs "x"))) := loginC_wrong (.obj 1) (.obj 2) [okN, okN, .ok (Dt.tupleV [st "NO", V.list [b8 "x", b8 "y"]])] e0 (by decide +kernel)
/-- The capabilities are not read again. -/
theorem loginC_wrong5 : ¬loginLaw (fun u p => do let r ← plainC (st "LOGIN") [.by_ "self._astring" u, .by_ "self._quote" p]; set "self.state" (st "AUTH"); return r) := loginC_wrong (.obj 1) (.obj 2) [okN, okN, ok2 "OK"] e0 (by decide +kernel)
/-- The state is AUTH only after the capabilities. -/
theorem loginC_wrong6 : ¬loginLaw (fun u p => tryX (login u p) ["ValueError"] fun e => do set "self.state" .none; raise e) := loginC_wrong (.obj 1) (.obj 2) [okN, okN, ok2 "OK", boom] e0 (by decide +kernel)
def authenticateLaw (p : V → V → M V) : Prop := ∀ (m : V) (a : V) (w s), AuthenticateAt m a w s (p m a w s)
theorem authenticate_here : authenticateLaw authenticate := fun _ _ _ _ => authenticate_iff.2 rfl
theorem authenticateC_wrong {p : V → V → M V} (m : V) (a : V) (ws s) (hd : look attrsC (p m a (tell ws) s) ≠ look attrsC (authenticate m a (tell ws) s)) : ¬authenticateLaw p := fun L => law_wrong (fun _ _ _ => authenticate_iff) attrsC _ _ hd (L m a _ _)
/-- The mechanism is sent as it was written. -/
theorem authenticateC_wrong1 : ¬authenticateLaw (fun m a => relog "self._atom" (fun c => { c with args := [m] }) (authenticate m a)) := authenticateC_wrong (st "plain") (.obj 1) [.ok (.obj 7), .ok (.obj 8), okN, ok2 "OK"] e0 (by decide +kernel)
/-- The object itself is the literal. -/
theorem authenticateC_wrong2 : ¬authenticateLaw (fun m a => do let r ← authenticate m a; set "self.literal" a; return r) := authenticateC_wrong (st "plain") (.obj 1) [.ok (.obj 7), .ok (.obj 8), okN, ok2 "OK"] e0 (by decide +kernel)
/-- An answer that is not OK is given back. -/
theorem authenticateC_wrong3 : ¬authenticateLaw (fun m a => tryX (authenticate m a) ["error"] fun _ => return .none) := authenticateC_wrong (st "plain") (.obj 1) [.ok (.obj 7), .ok (.obj 8), okN, ok2 "NO"] e0 (by decide +kernel)
/-- The state stays. -/
theorem authenticateC_wrong4 : ¬authenticateLaw (fun m a => do let r ← authenticate m a; set "self.state" (st "NONAUTH"); return r) := authenticateC_wrong (st "plain") (.obj 1) [.ok (.obj 7), .ok (.obj 8), okN, ok2 "OK"] e0 (by decide +kernel)
/-- The name is quoted. -/
theorem authenticateC_wrong5 : ¬authenticateLaw (fun m a => relog "self._atom" (fun c => { c with fn := cs "self._astring" }) (authenticate m a)) := authenticateC_wrong (st "plain") (.obj 1) [.ok (.obj 7), .ok (.obj 8), okN, ok2 "OK"] e0 (by decide +kernel)
def loginCramLaw (p : V → V → M V) : Prop := ∀ (u : V) (k : V) (w s), LoginCramAt u k w s (p u k w s)
theorem loginCram_here : loginCramLaw loginCram := fun _ _ _ _ => loginCram_iff.2 rfl
theorem loginCramC_wrong {p : V → V → M V} (u : V) (k : V) (ws s) (hd : look attrsC (p u k (tell ws) s) ≠ look attrsC (loginCram u k (tell ws) s)) : ¬loginCramLaw p := fun L => law_wrong (fun _ _ _ => loginCram_iff) attrsC _ _ hd (L u k _ _)
/-- The password is not kept. -/
theorem loginCramC_wrong1 : ¬loginCramLaw (fun u _ => loginCram u .none) := loginCramC_wrong (.obj 1) (.obj 2) [okN] e0 (by decide +kernel)
/-- The two change places. -/
theorem loginCramC_wrong2 : ¬loginCramLaw (fun u p => loginCram p u) := loginCramC_wrong (.obj 1) (.obj 2) [okN] e0 (by decide +kernel)
/-- Another mechanism -/
theorem loginCramC_wrong3 : ¬loginCramLaw (fun u p => do set "self.user" u; set "self.password" p; call "self.authenticate" [st "PLAIN", cls "self._CRAM_MD5_AUTH"]) := loginCramC_wrong (.obj 1) (.obj 2) [okN] e0 (by decide +kernel)
/-- An error of the server is passed over. -/
theorem loginCramC_wrong4 : ¬loginCramLaw (fun u p => tryX (loginCram u p) ["ValueError"] fun _ => return .none) := loginCramC_wrong (.obj 1) (.obj 2) [boom] e0 (by decide +kernel)
def cramAuthLaw (p : V → M V) : Prop := ∀ (c : V) (w s), CramAuthAt c w s (p c w s)
theorem cramAuth_here : cramAuthLaw cramAuth := fun _ _ _ => cramAuth_iff.2 rfl
theorem cramAuthC_wrong {p : V → M V} (c : V) (ws s) (hd : look attrsC (p c (tell ws) s) ≠ look attrsC (cramAuth c (tell ws) s)) : ¬cramAuthLaw p := fun L => law_wrong (fun _ _ _ => cramAuth_iff) attrsC _ _ hd (L c _ _)
/-- Another hash -/
theorem cramAuthC_wrong1 : ¬cramAuthLaw (fun c => relog "hmac.HMAC" (fun k => { k with args := k.args.set 2 (st "sha256") }) (cramAuth c)) := cramAuthC_wrong (.obj 1) [.ok (.obj 2), okS "0a"] (have_ [("self.user", st "me"), ("self.password", st "é")]) (by decide +kernel)
/-- No blank before the digest -/
theorem cramAuthC_wrong2 : ¬cramAuthLaw (fun c => do let _ ← cramAuth c; return st "me0a") := cramAuthC_wrong (.obj 1) [.ok (.obj 2), okS "0a"] (have_ [("self.user", st "me"), ("self.password", st "é")]) (by decide +kernel)
/-- The ValueError goes on. -/
theorem cramAuthC_wrong3 : ¬cramAuthLaw (fun c => tryX (cramAuth c) ["error"] fun _ => raise (valueX "x")) := cramAuthC_wrong (.obj 1) [boom] (have_ [("self.user", st "me"), ("self.password", st "é")]) (by decide +kernel)
/-- A text is the key as it is. -/
theorem cramAuthC_wrong4 : ¬cramAuthLaw (fun c => relog "hmac.HMAC" (fun k => { k with args := k.args.set 0 (st "é") }) (cramAuth c)) := cramAuthC_wrong (.obj 1) [.ok (.obj 2), okS "0a"] (have_ [("self.user", st "me"), ("self.password", st "é")]) (by decide +kernel)
/-- Challenge and password change places. -/
theorem cramAuthC_wrong5 : ¬cramAuthLaw (fun c => relog "hmac.HMAC" (fun k => { k with args := [c, bytesV [195, 169], st "md5"] }) (cramAuth c)) := cramAuthC_wrong (.obj 1) [.ok (.obj 2), okS "0a"] (have_ [("self.user", st "me"), ("self.password", st "é")]) (by decide +kernel)
def logoutLaw (p : M V) : Prop := ∀ (w s), LogoutAt w s (p w s)
theorem logout_here : logoutLaw logout := fun _ _ => logout_iff.2 rfl
theorem logoutC_wrong {p : M V} (ws s) (hd : look attrsC (p (tell ws) s) ≠ look attrsC (logout (tell ws) s)) : ¬logoutLaw p := fun L => law_wrong (fun _ _ _ => logout_iff) attrsC _ _ hd (L _ _)
/-- The socket stays open. -/
theorem logoutC_wrong1 : ¬logoutLaw (do set "self.state" (st "LOGOUT"); plainC (st "LOGOUT") []) := logoutC_wrong [ok2 "BYE"] e0 (by decide +kernel)
/-- The state stays. -/
theorem logoutC_wrong2 : ¬logoutLaw (do let r ← logout; set "self.state" (st "AUTH"); return r) := logoutC_wrong [ok2 "BYE"] e0 (by decide +kernel)
/-- The socket is closed after an error too. -/
theorem logoutC_wrong3 : ¬logoutLaw (tryX logout ["ValueError"] fun e => do let _ ← call "self.shutdown"; raise e) := logoutC_wrong [boom] e0 (by decide +kernel)
/-- Nothing is given back. -/
theorem logoutC_wrong4 : ¬logoutLaw (do let _ ← logout; return .none) := logoutC_wrong [ok2 "BYE"] e0 (by decide +kernel)
def leaveLaw (n : String) (p : M V) : Prop := ∀ w s, LeavingAt n w s (p w s)
theorem leave_here (n : String) : leaveLaw n (leaving n) := fun _ _ => leaving_iff.2 rfl
theorem leaveC_wrong {n p} (l) (d : look attrsC (p (tell l) e0) ≠ look attrsC (leaving n (tell l) e0)) : ¬leaveLaw n p := fun L => law_wrong (fun _ _ _ => leaving_iff) attrsC _ _ d (L _ _)
/-- The other command of the two is sent. -/
theorem closeC_wrong1 : ¬leaveLaw "CLOSE" (leaving "UNSELECT") := leaveC_wrong [ok2 "OK"] (by decide +kernel)
/-- After an error the state stays. -/
theorem closeC_wrong2 : ¬leaveLaw "CLOSE" (do let r ← plainC (st "CLOSE") []; let (t, d) ← unpack2 r; set "self.state" (st "AUTH"); return Dt.tupleV [t, d]) := leaveC_wrong [boom] (by decide +kernel)
/-- The state is that before a login. -/
theorem closeC_wrong3 : ¬leaveLaw "CLOSE" (do let r ← leaving "CLOSE"; set "self.state" (st "NONAUTH"); return r) := leaveC_wrong [ok2 "OK"] (by decide +kernel)
/-- An error is passed over. -/
theorem closeC_wrong4 : ¬leaveLaw "CLOSE" (tryX (leaving "CLOSE") ["ValueError"] fun _ => return .none) := leaveC_wrong [boom] (by decide +kernel)
/-- The other command of the two is sent. -/
theorem unselectC_wrong1 : ¬leaveLaw "UNSELECT" (leaving "CLOSE") := leaveC_wrong [ok2 "OK"] (by decide +kernel)
/-- After an error the state stays. -/
theorem unselectC_wrong2 : ¬leaveLaw "UNSELECT" (do let r ← plainC (st "UNSELECT") []; let (t, d) ← unpack2 r; set "self.state" (st "AUTH"); return Dt.tupleV [t, d]) := leaveC_wrong [boom] (by decide +kernel)
/-- The state is that before a login. -/
theorem unselectC_wrong3 : ¬leaveLaw "UNSELECT" (do let r ← leaving "UNSELECT"; set "self.state" (st "NONAUTH"); return r) := leaveC_wrong [ok2 "OK"] (by decide +kernel)
/-- An error is passed over. -/
theorem unselectC_wrong4 : ¬leaveLaw "UNSELECT" (tryX (leaving "UNSELECT") ["ValueError"] fun _ => return .none) := leaveC_wrong [boom] (by decide +kernel)
/-! ### select, enable, starttls, idle -/
def selectLaw (p : O → O → M V) : Prop := ∀ b r b' r', Arg b (st "INBOX") b' → Arg r (.bool false) r' → ∀ w s, SelectAt b' r' w s (p b r w s)
def selectA (b r : O) : M V := select (dflt b (st "INBOX")) (dflt r (.bool false))
theorem select_here : selectLaw selectA := fun _ _ _ _ h k _ _ => by rw [arg_iff.1 h, arg_iff.1 k]; exact select_iff.2 rfl
/-- The world where the command leaves the responses u -/
def after (r : V) (u : List (String × List V)) : World := ⟨fun c s => (.ok (if c.fn = cs "self._simple_command" then r else .none), if c.fn = cs "self._simple_command" then fun k => if k = cs "self.untagged_responses" then some (dictS u) else s.attrs k else s.attrs), fun _ _ => ([], none)⟩
def pair2 (t : String) : V := Dt.tupleV [st t, V.list [b8 "x"]]
def oldS : S := quiet [("self.state", st "SELECTED"), ("self.untagged_responses", dictS [("EXISTS", [b8 "3"])])]
theorem selectC_wrong {p} (b r w s) (d : look attrsC (p b r w s) ≠ look attrsC (selectA b r w s)) : ¬selectLaw p := fun L => law_wrong (fun _ _ _ => select_iff) attrsC _ _ d (L b r _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- Without a mailbox the name is empty. -/
theorem selectC_wrong1 : ¬selectLaw (fun b r => selectA (some (dflt b (st ""))) r) := selectC_wrong none none (after (pair2 "OK") []) oldS (by decide +kernel)
/-- SELECT is sent for a true readonly. -/
theorem selectC_wrong2 : ¬selectLaw (fun b r => relog "self._simple_command" (fun c => { c with args := c.args.set 0 (st "SELECT") }) (selectA b r)) := selectC_wrong none (some (.bool true)) (after (pair2 "OK") []) oldS (by decide +kernel)
/-- Without readonly the mailbox is opened to be read only. -/
theorem selectC_wrong3 : ¬selectLaw (fun b r => selectA b (some (dflt r (.bool true)))) := selectC_wrong none none (after (pair2 "OK") []) oldS (by decide +kernel)
/-- A mailbox that may only be read is no error. -/
theorem selectC_wrong4 : ¬selectLaw (fun b r => tryX (selectA b r) ["readonly"] fun _ => return .none) := selectC_wrong none none (after (pair2 "OK") [("READ-ONLY", [.none])]) oldS (by decide +kernel)
/-- READ-ONLY is an error for a true readonly too. -/
theorem selectC_wrong5 : ¬selectLaw (fun b r => do let v ← selectA b r; onSome (← getK "untagged_responses" (st "READ-ONLY")) (fun _ => raise (readonlyX (cs "x"))) (return v)) := selectC_wrong none (some (.bool true)) (after (pair2 "OK") [("READ-ONLY", [.none])]) oldS (by decide +kernel)
/-- After NO the old mailbox stays selected. -/
theorem selectC_wrong6 : ¬selectLaw (fun b r => do let v ← selectA b r; set "self.state" (st "SELECTED"); return v) := selectC_wrong none none (after (pair2 "NO") []) oldS (by decide +kernel)
/-- The old responses stay. -/
theorem selectC_wrong7 : ¬selectLaw (fun b r => do let u ← im "untagged_responses"; let v ← selectA b r; set "self.untagged_responses" u; return v) := selectC_wrong none none (tell [okN, ok2 "OK"]) oldS (by decide +kernel)
/-- Without EXISTS the list is empty. -/
theorem selectC_wrong8 : ¬selectLaw (fun b r => do let (t, _) ← unpack2 (← selectA b r); return Dt.tupleV [t, V.list []]) := selectC_wrong none none (after (pair2 "OK") []) oldS (by decide +kernel)
/-- The data of the command are given back, not EXISTS. -/
theorem selectC_wrong9 : ¬selectLaw (fun b r => do let _ ← selectA b r; return pair2 "OK") := selectC_wrong none none (after (pair2 "OK") [("EXISTS", [b8 "3"])]) oldS (by decide +kernel)
/-- `self.untagged_responses.clear()`: the dict that is there is emptied. -/
theorem selectC_wrong10 : ¬selectLaw (fun b r => emptied "self.untagged_responses" (selectA b r)) := selectC_wrong none none (after (pair2 "OK") []) oldS (by decide +kernel)
def enableLaw (p : V → M V) : Prop := ∀ (c : V) (w s), EnableAt c w s (p c w s)
theorem enable_here : enableLaw enable := fun _ _ _ => enable_iff.2 rfl
theorem enableC_wrong {p : V → M V} (c : V) (ws s) (hd : look attrsC (p c (tell ws) s) ≠ look attrsC (enable c (tell ws) s)) : ¬enableLaw p := fun L => law_wrong (fun _ _ _ => enable_iff) attrsC _ _ hd (L c _ _)
/-- The server is asked without a look at its capabilities. -/
theorem enableC_wrong1 : ¬enableLaw (fun c => plainC (st "ENABLE") [.raw c]) := enableC_wrong (st "x") [ok2 "OK"] (quiet [("self.capabilities", Dt.tupleV [st "IDLE"])]) (by decide +kernel)
/-- Only capitals are seen. -/
theorem enableC_wrong2 : ¬enableLaw (fun c => plainC (st "ENABLE") [.raw c]) := enableC_wrong (st "utf8=accept") [ok2 "OK"] (quiet [("self.capabilities", Dt.tupleV [st "ENABLE", st "STARTTLS"])]) (by decide +kernel)
/-- The mode changes after every answer. -/
theorem enableC_wrong3 : ¬enableLaw (fun c => do let r ← enable c; let _ ← call "self._mode_utf8"; return r) := enableC_wrong (st "UTF8=ACCEPT") [ok2 "NO"] (quiet [("self.capabilities", Dt.tupleV [st "ENABLE", st "STARTTLS"])]) (by decide +kernel)
/-- The mode changes for every capability. -/
theorem enableC_wrong4 : ¬enableLaw (fun c => do let r ← enable c; let _ ← call "self._mode_utf8"; return r) := enableC_wrong (st "CONDSTORE") [ok2 "OK"] (quiet [("self.capabilities", Dt.tupleV [st "ENABLE", st "STARTTLS"])]) (by decide +kernel)
/-- Bytes are no error. -/
theorem enableC_wrong5 : ¬enableLaw (fun c => tryX (enable c) ["TypeError"] fun _ => return pair2 "OK") := enableC_wrong (b8 "UTF8=ACCEPT") [ok2 "OK"] (quiet [("self.capabilities", Dt.tupleV [st "ENABLE", st "STARTTLS"])]) (by decide +kernel)
def starttlsLaw (p : O → M V) : Prop := ∀ c c', Arg c .none c' → ∀ w s, StarttlsAt c' w s (p c w s)
def starttlsA (c : O) : M V := starttls (dflt c .none)
theorem starttls_here : starttlsLaw starttlsA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact starttls_iff.2 rfl
def tlsS (ssl done : Bool) (caps : List String) : S := quiet [("HAVE_SSL", .bool ssl), ("self._tls_established", .bool done), ("self.capabilities", Dt.tupleV (caps.map st)), ("self.sock", .obj 5), ("self.host", st "h"), ("self._imaplib_file", .obj 6)]
theorem starttlsC_wrong {p} (c l s) (d : look attrsC (p c (tell l) s) ≠ look attrsC (starttlsA c (tell l) s)) : ¬starttlsLaw p := fun L => law_wrong (fun _ _ _ => starttls_iff) attrsC _ _ d (L c _ (arg_iff.2 rfl) _ _)
/-- Python without ssl is not looked at. -/
theorem starttlsC_wrong1 : ¬starttlsLaw (fun c => seen "HAVE_SSL" (.bool true) (starttlsA c)) := starttlsC_wrong none [] (tlsS false false ["STARTTLS"]) (by decide +kernel)
/-- A second TLS session is begun. -/
theorem starttlsC_wrong2 : ¬starttlsLaw (fun c => seen "self._tls_established" (.bool false) (starttlsA c)) := starttlsC_wrong (some (.obj 1)) [ok2 "NO"] (tlsS true true ["STARTTLS"]) (by decide +kernel)
/-- The capabilities are not looked at. -/
theorem starttlsC_wrong3 : ¬starttlsLaw (fun c => seen "self.capabilities" (Dt.tupleV [st "STARTTLS"]) (starttlsA c)) := starttlsC_wrong (some (.obj 1)) [ok2 "NO"] (tlsS true false []) (by decide +kernel)
/-- The name of the host is not checked. -/
theorem starttlsC_wrong4 : ¬starttlsLaw (fun c => relog "call" (fun k => { k with kw := [] }) (starttlsA c)) := starttlsC_wrong (some (.obj 1)) [ok2 "OK", okN, .ok (.obj 9), .ok (.obj 7), .ok (.obj 8), okN, okN] (tlsS true false ["STARTTLS"]) (by decide +kernel)
/-- The method of the context is looked up after the socket and the host. -/
theorem starttlsC_wrong9 : ¬starttlsLaw (fun c => tryX (starttlsA c) ["AttributeError"] fun e => do let _ ← im "sock"; let _ ← im "host"; raise e) := starttlsC_wrong (some (.obj 1)) [ok2 "OK", okN, .error (attrX .none "wrap_socket")] (quiet [("HAVE_SSL", .bool true), ("self._tls_established", .bool false), ("self.capabilities", Dt.tupleV [st "STARTTLS"]), ("self.sock", .obj 5)]) (by decide +kernel)
/-- An answer that is not OK leaves the connection open as it is. -/
theorem starttlsC_wrong5 : ¬starttlsLaw (fun c => tryX (starttlsA c) ["error"] fun _ => return .none) := starttlsC_wrong (some (.obj 1)) [ok2 "NO"] (tlsS true false ["STARTTLS"]) (by decide +kernel)
/-- The capabilities from before TLS stay. -/
theorem starttlsC_wrong6 : ¬starttlsLaw (fun c w s => match starttlsA c w s with | (r, t) => (r, { t with log := t.log.filter fun k => !(k.fn == cs "self._get_capabilities") })) := starttlsC_wrong (some (.obj 1)) [ok2 "OK", okN, .ok (.obj 9), .ok (.obj 7), .ok (.obj 8), okN, okN] (tlsS true false ["STARTTLS"]) (by decide +kernel)
/-- Without a context nothing is done. -/
theorem starttlsC_wrong7 : ¬starttlsLaw (fun c => if dflt c .none = V.none then return .none else starttlsA c) := starttlsC_wrong none [.ok (.obj 1), ok2 "NO"] (tlsS true false ["STARTTLS"]) (by decide +kernel)
/-- TLS is not noted. -/
theorem starttlsC_wrong8 : ¬starttlsLaw (fun c => do let r ← starttlsA c; set "self._tls_established" (.bool false); return r) := starttlsC_wrong (some (.obj 1)) [ok2 "OK", okN, .ok (.obj 9), .ok (.obj 7), .ok (.obj 8), okN, okN] (tlsS true false ["STARTTLS"]) (by decide +kernel)
/-- A left out duration is None. -/
def idleLaw (p : O → M V) : Prop := ∀ d d', Arg d .none d' → ∀ w s, p d w s = w.ask "Idler" [cls "self", d'] s
theorem idle_here : idleLaw idle := fun _ _ h _ _ => by rw [arg_iff.1 h]; rfl
theorem idleC_wrong {p} (d l) (h : look [] (p d (tell l) e0) ≠ look [] (idle d (tell l) e0)) : ¬idleLaw p := fun L => off [] (L d _ (arg_iff.2 rfl) _ _) h
/-- The duration is left out. -/
theorem idleC_wrong1 : ¬idleLaw (fun _ => idle none) := idleC_wrong (some (.int 5)) [okN] (by decide +kernel)
/-- Without a duration it ends after 29 minutes. -/
theorem idleC_wrong2 : ¬idleLaw (fun d => idle (some (dflt d (.int 1740)))) := idleC_wrong none [okN] (by decide +kernel)
/-- The two arguments change places. -/
theorem idleC_wrong3 : ¬idleLaw (fun d => call "Idler" [dflt d .none, cls "self"]) := idleC_wrong none [okN] (by decide +kernel)
/-- An error is passed over. -/
theorem idleC_wrong4 : ¬idleLaw (fun d => tryX (idle d) ["ValueError"] fun _ => return .none) := idleC_wrong none [boom] (by decide +kernel)
/-! ### uid -/
def uidS (state : String) : S := quiet [("self.state", st state), ("Commands", dictV (["COPY", "FETCH", "STORE", "SORT", "THREAD", "SEARCH", "EXPUNGE"].map fun n => (st n, Dt.tupleV [st "SELECTED"])))]
def uidLaw (p : V → List V → M V) : Prop := ∀ (c : V) (l : List V) (w s), UidAt c l w s (p c l w s)
theorem uid_here : uidLaw uid := fun _ _ _ _ => uid_iff.2 rfl
theorem uidC_wrong {p : V → List V → M V} (c : V) (l : List V) (ws s) (hd : look attrsC (p c l (tell ws) s) ≠ look attrsC (uid c l (tell ws) s)) : ¬uidLaw p := fun L => law_wrong (fun _ _ _ => uid_iff) attrsC _ _ hd (L c l _ _)
/-- The responses are always looked for under FETCH. -/
theorem uidC_wrong1 : ¬uidLaw (fun c l => relog "self._untagged_response" (fun k => { k with args := k.args.set 2 (st "FETCH") }) (uid c l)) := uidC_wrong (st "search") [.obj 1] [okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The responses of COPY are looked for under COPY. -/
theorem uidC_wrong2 : ¬uidLaw (fun c l => relog "self._untagged_response" (fun k => { k with args := k.args.set 2 (st "COPY") }) (uid c l)) := uidC_wrong (st "copy") [.obj 1, .obj 2] [okN, okN, okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The state is not looked at. -/
theorem uidC_wrong3 : ¬uidLaw (fun c l => seen "self.state" (st "SELECTED") (uid c l)) := uidC_wrong (st "search") [] [okN, ok2 "OK"] (uidS "AUTH") (by decide +kernel)
/-- A name that is not known is sent. -/
theorem uidC_wrong4 : ¬uidLaw (fun c l => tryX (uid c l) ["error"] fun _ => plainC (st "UID") (.raw c :: raws l)) := uidC_wrong (st "nope") [] [ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The arguments of FETCH are sent as they stand. -/
theorem uidC_wrong5 : ¬uidLaw (fun c l => do let c ← upperM c; keptC (st "UID") (.by_ "self._atom" c :: raws l) (st "FETCH")) := uidC_wrong (st "fetch") [.obj 1, .obj 2] [okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- COPY may have more than two arguments. -/
theorem uidC_wrong6 : ¬uidLaw (fun c l => uid c (l.take 2)) := uidC_wrong (st "copy") [.obj 1, .obj 2, .obj 3] [okN, okN, okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- A missing charset of SORT is None. -/
theorem uidC_wrong7 : ¬uidLaw (fun c l => uid c (if l.length = 1 then l ++ [.none] else l)) := uidC_wrong (st "sort") [.obj 1] [okN, okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The flags of STORE are sent as they stand. -/
theorem uidC_wrong8 : ¬uidLaw (fun c l w s => match uid c l w s with | (r, t) => (r, { t with log := t.log.filter fun k => !(k.fn == cs "self._set_quote") })) := uidC_wrong (st "store") [.obj 1, .obj 2, .obj 3] [okN, okN, okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The algorithm of THREAD is put in parentheses. -/
theorem uidC_wrong9 : ¬uidLaw (fun c l => relog "self._atom" (fun k => if k.args = [.obj 1] then { k with fn := cs "self._set_quote" } else k) (uid c l)) := uidC_wrong (st "thread") [.obj 1, .none] [okN, okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-- The command is sent as it was written. -/
theorem uidC_wrong10 : ¬uidLaw (fun c l => relog "self._atom" (fun k => { k with args := [c] }) (uid c l)) := uidC_wrong (st "search") [] [okN, ok2 "OK"] (uidS "SELECTED") (by decide +kernel)
/-! ### The three statements -/
def VerbsHere : Prop := checkLaw check ∧ copyLaw copy ∧ createLaw create ∧ deleteLaw delete ∧ deleteaclLaw deleteacl ∧ proxyauthLaw proxyauth ∧ renameLaw rename ∧ setaclLaw setacl ∧ subscribeLaw subscribe ∧ unsubscribeLaw unsubscribe ∧ noopLaw noop ∧ xatomLaw xatom ∧ appendLaw append
theorem verbsHere : VerbsHere := ⟨check_here, copy_here, create_here, delete_here, deleteacl_here, proxyauth_here, rename_here, setacl_here, subscribe_here, unsubscribe_here, noop_here, xatom_here, append_here⟩
def ListsHere : Prop := capabilityLaw capability ∧ expungeLaw expunge ∧ namespaceLaw namespace_ ∧ fetchLaw fetch ∧ getaclLaw getacl ∧ getannotationLaw getannotation ∧ getquotaLaw getquota ∧ myrightsLaw myrights ∧ partialLaw partial_ ∧ setquotaLaw setquota ∧ statusLaw status ∧ setannotationLaw setannotation ∧ storeLaw store_ ∧ sortLaw sort ∧ threadLaw thread ∧ searchLaw search ∧ getquotarootLaw getquotaroot ∧ recentLaw recent ∧ responseLaw response ∧ boxLaw "LIST" (boxesA "LIST") ∧ boxLaw "LSUB" (boxesA "LSUB")
theorem listsHere : ListsHere := ⟨capability_here, expunge_here, namespace_here, fetch_here, getacl_here, getannotation_here, getquota_here, myrights_here, partial_here, setquota_here, status_here, setannotation_here, store_here, sort_here, thread_here, search_here, getquotaroot_here, recent_here, response_here, box_here _, box_here _⟩
def SessionHere : Prop := loginLaw login ∧ authenticateLaw authenticate ∧ loginCramLaw loginCram ∧ cramAuthLaw cramAuth ∧ logoutLaw logout ∧ selectLaw selectA ∧ enableLaw enable ∧ starttlsLaw starttlsA ∧ idleLaw idle ∧ uidLaw uid ∧ leaveLaw "CLOSE" (leaving "CLOSE") ∧ leaveLaw "UNSELECT" (leaving "UNSELECT")
theorem sessionHere : SessionHere := ⟨login_here, authenticate_here, loginCram_here, cramAuth_here, logout_here, select_here, enable_here, starttls_here, idle_here, uid_here, leave_here _, leave_here _⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
