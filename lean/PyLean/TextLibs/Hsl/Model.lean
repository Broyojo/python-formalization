import PyLean.TextLibs.Cpr.Model
import PyLean.TextLibs.Aio.Shown
import PyLean.TextLibs.Hma.Model

/-! Lib/hashlib.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def hslCache : V := cls "__builtin_constructor_cache"
/-- The module of a name, and for each of its constructors the keys in the cache and the name in the module (:93-119) -/
def hslGroup (t : T) : Option (String × List (String × List String)) :=
  if t = cs "SHA1" ∨ t = cs "sha1" then some ("_sha1", [("sha1", ["SHA1", "sha1"])])
  else if t = cs "MD5" ∨ t = cs "md5" then some ("_md5", [("md5", ["MD5", "md5"])])
  else if t = cs "SHA256" ∨ t = cs "sha256" ∨ t = cs "SHA224" ∨ t = cs "sha224" then some ("_sha2", [("sha224", ["SHA224", "sha224"]), ("sha256", ["SHA256", "sha256"])])
  else if t = cs "SHA512" ∨ t = cs "sha512" ∨ t = cs "SHA384" ∨ t = cs "sha384" then some ("_sha2", [("sha384", ["SHA384", "sha384"]), ("sha512", ["SHA512", "sha512"])])
  else if t = cs "blake2b" ∨ t = cs "blake2s" then some ("_blake2", [("blake2b", ["blake2b"]), ("blake2s", ["blake2s"])])
  else if t = cs "sha3_224" ∨ t = cs "sha3_256" ∨ t = cs "sha3_384" ∨ t = cs "sha3_512" then some ("_sha3", [("sha3_224", ["sha3_224"]), ("sha3_256", ["sha3_256"]), ("sha3_384", ["sha3_384"]), ("sha3_512", ["sha3_512"])])
  else if t = cs "shake_128" ∨ t = cs "shake_256" then some ("_sha3", [("shake_128", ["shake_128"]), ("shake_256", ["shake_256"])])
  else none
/-- `cache[K] = cache[k] = m.n` for each constructor -/
def hslTurn (m : V) (p : List (String × List String)) : L ((List (String × List String)) ⊕ Unit) := optL p.head? (fun q => (do let x ← rd m q.1; let _ ← forL (V.list (q.2.map st)) () fun _ k => (do let _ ← lift (itemSet hslCache k x); return () : L Unit); return .inl p.tail)) (return .inr ())
def HslTurn (m : V) (w : World) (p : List (String × List String)) (s : S) (y : R ((List (String × List String)) ⊕ Unit)) : Prop := (∀ q, p.head? = some q → ReadP m q.1 w s y fun x s => For (V.list (q.2.map st)) () (fun _ k s z' => ItemSet hslCache k x w s z' fun s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.inl p.tail), s)) ∧ (p.head? = none → y = (.ok (.inr ()), s))
theorem hslTurn_iff {m w p s y} : HslTurn m w p s y ↔ Gives (hslTurn m p) w s y := by
  unfold HslTurn hslTurn; exact optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)
/-- :92-121 -/
def hslLoad (t : T) : L V := do match ← tryL (α := V) (optL (hslGroup t) (fun g => (do let m ← fn "import" [st g.1] []; let _r ← loop (hslTurn m) g.2; return V.none)) (return V.none)) ["ImportError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def HslLoad (t : T) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => (∀ g, (hslGroup t) = some g → On (w.ask "import" [st g.1] s []) z' fun m s => Behind (Runs (HslTurn m w) g.2 s) z' fun _r s => z' = (.ok (V.none), s)) ∧ ((hslGroup t) = none → z' = (.ok (V.none), s))) ["ImportError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem hslLoad_iff {t w s y} : HslLoad t w s y ↔ Gives (hslLoad t) w s y := by
  unfold HslLoad hslLoad; exact caught_iff (fun _ => optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := HslTurn _ w) (step := hslTurn _) fun _ _ _ => hslTurn_iff) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- __get_builtin_constructor(name) (:82-129) -/
def hslBuiltin (v : V) : L V := optL (hmaText v) (fun t => (do let c ← me hslCache "get" [v] []; if c = .none then do let _ ← hslLoad t; let c ← me hslCache "get" [v] []; if c = .none then fail (valueX (cs "unsupported hash algorithm " ++ t)) else return c else return c)) (do if isObj v = true then do let k ← fn "type" [v] []; let k ← rd k "__name__"; let k ← lift (strA k); fail (typeX (cs "new() argument 'name' must be str, not " ++ k)) else fail (typeX (cs "new() argument 'name' must be str, not " ++ kindName v)))
def HslBuiltin (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → MethK hslCache "get" [v] [] w s y fun c s => (c = .none → Behind (HslLoad t w s) y fun _ s => MethK hslCache "get" [v] [] w s y fun c s => (c = .none → y = (.error (valueX (cs "unsupported hash algorithm " ++ t)), s)) ∧ (¬c = .none → y = (.ok (c), s))) ∧ (¬c = .none → y = (.ok (c), s))) ∧ ((hmaText v) = none → (isObj v = true → On (w.ask "type" [v] s []) y fun k s => ReadP k "__name__" w s y fun k s => StrA k w s y fun k s => y = (.error (typeX (cs "new() argument 'name' must be str, not " ++ k)), s)) ∧ (¬(isObj v = true) → y = (.error (typeX (cs "new() argument 'name' must be str, not " ++ kindName v)), s)))
theorem hslBuiltin_iff {v w s y} : HslBuiltin v w s y ↔ Gives (hslBuiltin v) w s y := by
  unfold HslBuiltin hslBuiltin; exact optL_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (behind_iff (fun _ => hslLoad_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_raise) (gives_pure)) (gives_pure)) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise) (gives_raise))
def hslAsk : String := "__get_builtin_constructor"
/-- __get_openssl_constructor(name) (:132-159) for a str -/
def hslOpen (n : String) : L V := do if n = "blake2b" ∨ n = "blake2s" then fn hslAsk [st n] [] >>= fun r => return r else do match ← tryL (α := V) (do let f ← rd (cls "_hashlib") ("openssl_" ++ n); let _ ← app f [] [(cs "usedforsecurity", .bool false)]; return f) ["AttributeError", "ValueError"] with | .inl e => (fn hslAsk [st n] (handling e) >>= fun r => return r) | .inr f => (return f)
def HslOpen (n : String) (w : World) (s : S) (y : R V) : Prop := (n = "blake2b" ∨ n = "blake2s" → On (w.ask hslAsk [st n] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(n = "blake2b" ∨ n = "blake2s") → Caught (fun z' : R V => ReadP (cls "_hashlib") ("openssl_" ++ n) w s z' fun f s => Called f [] [(cs "usedforsecurity", .bool false)] w s z' fun _ s => z' = (.ok (f), s)) ["AttributeError", "ValueError"] y (fun e s => On (w.ask hslAsk [st n] s (handling e)) y fun r s => y = (.ok (r), s)) (fun f s => y = (.ok (f), s)))
theorem hslOpen_iff {n w s y} : HslOpen n w s y ↔ Gives (hslOpen n) w s y := by
  unfold HslOpen hslOpen; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure))
structure HslNewBy where
  name : V
  args : List V := []
  kw : Names := []
/-- __py_new(name, *args, **kwargs) (:162-167) -/
def hslNew (a : HslNewBy) : L V := do let f ← fn hslAsk [a.name] []; app f a.args a.kw >>= fun r => return r
def HslNew (a : HslNewBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask hslAsk [a.name] s []) y fun f s => Called f a.args a.kw w s y fun r s => y = (.ok (r), s)
theorem hslNew_iff {a w s y} : HslNew a w s y ↔ Gives (hslNew a) w s y := by
  unfold HslNew hslNew; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- __hash_new(name, *args, **kwargs) (:170-186) -/
def hslHashNew (a : HslNewBy) : L V := do if kindName a.name ∈ [cs "list", cs "dict", cs "bytearray"] then fail (typeX (cs "cannot use '" ++ (kindName a.name ++ (cs "' as a set element (unhashable type: '" ++ (kindName a.name ++ cs "')"))))) else do if a.name = st "blake2b" ∨ a.name = st "blake2s" then hslNew a >>= fun r => return r else do match ← tryL (α := V) (fn "_hashlib.new" (a.name :: a.args) a.kw >>= fun r => return r) ["ValueError"] with | .inl e => (do let f ← fn hslAsk [a.name] (handling e); app f a.args (a.kw ++ handling e) >>= fun r => return r) | .inr r => (return r)
def HslHashNew (a : HslNewBy) (w : World) (s : S) (y : R V) : Prop := (kindName a.name ∈ [cs "list", cs "dict", cs "bytearray"] → y = (.error (typeX (cs "cannot use '" ++ (kindName a.name ++ (cs "' as a set element (unhashable type: '" ++ (kindName a.name ++ cs "')"))))), s)) ∧ (¬(kindName a.name ∈ [cs "list", cs "dict", cs "bytearray"]) → (a.name = st "blake2b" ∨ a.name = st "blake2s" → Behind (HslNew a w s) y fun r s => y = (.ok (r), s)) ∧ (¬(a.name = st "blake2b" ∨ a.name = st "blake2s") → Caught (fun z' : R V => On (w.ask "_hashlib.new" (a.name :: a.args) s a.kw) z' fun r s => z' = (.ok (r), s)) ["ValueError"] y (fun e s => On (w.ask hslAsk [a.name] s (handling e)) y fun f s => Called f a.args (a.kw ++ handling e) w s y fun r s => y = (.ok (r), s)) (fun r s => y = (.ok (r), s))))
theorem hslHashNew_iff {a w s y} : HslHashNew a w s y ↔ Gives (hslHashNew a) w s y := by
  unfold HslHashNew hslHashNew; exact gives_if (gives_raise) (gives_if (behind_iff (fun _ => hslNew_iff) fun _ _ => gives_pure) (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)))
/-- :231-234 -/
def hslStart (d : V) : L V := optL (hmaText d) (fun _t => (fn "new" [d] [] >>= fun o => return o)) (app d [] [] >>= fun o => return o)
def HslStart (d : V) (w : World) (s : S) (y : R V) : Prop := (∀ _t, (hmaText d) = some _t → On (w.ask "new" [d] s []) y fun o s => y = (.ok (o), s)) ∧ ((hmaText d) = none → Called d [] [] w s y fun o s => y = (.ok (o), s))
theorem hslStart_iff {d w s y} : HslStart d w s y ↔ Gives (hslStart d) w s y := by
  unfold HslStart hslStart; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- :242-246 -/
def hslReads (f : V) : L Bool := do let p ← tryA f "readinto"; optL p (fun _v => (do let p ← tryA f "readable"; optL p (fun _v => (askB f "readable" [] [] >>= fun b => return b)) (return false))) (return false)
def HslReads (f : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (TryA f "readinto" w s) y fun p s => (∀ _v, p = some _v → Behind (TryA f "readable" w s) y fun p s => (∀ _v, p = some _v → Behind (AskB f "readable" [] [] w s) y fun b s => y = (.ok (b), s)) ∧ (p = none → y = (.ok (false), s))) ∧ (p = none → y = (.ok (false), s))
theorem hslReads_iff {f w s y} : HslReads f w s y ↔ Gives (hslReads f) w s y := by
  unfold HslReads hslReads; exact behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- The truth of `size == 0` -/
def hslZero (n : V) : L Bool := do if isObj n = true then do let e ← fn "==" [n, .int 0] []; lift (truthM e) >>= fun e => return e else return cprAlike n (.int 0)
def HslZero (n : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj n = true → On (w.ask "==" [n, .int 0] s []) y fun e s => Truth e w s y fun e s => y = (.ok (e), s)) ∧ (¬(isObj n = true) → y = (.ok (cprAlike n (.int 0)), s))
theorem hslZero_iff {n w s y} : HslZero n w s y ↔ Gives (hslZero n) w s y := by
  unfold HslZero hslZero; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- One turn of the loop (:253-259) -/
def hslFeed (f o b v : V) (_u : Unit) : L (Unit ⊕ Unit) := do let n ← me f "readinto" [b] []; if n = .none then fail (builtinX "BlockingIOError" ["OSError"] (cs "I/O operation would block.")) else do let e ← hslZero n; if e = true then return .inr () else do let u ← rd o "update"; let x ← fn "view[:size]" [v, n] []; let _ ← app u [x] []; return .inl ()
def HslFeed (f o b v : V) (w : World) (_u : Unit) (s : S) (y : R (Unit ⊕ Unit)) : Prop := MethK f "readinto" [b] [] w s y fun n s => (n = .none → y = (.error (builtinX "BlockingIOError" ["OSError"] (cs "I/O operation would block.")), s)) ∧ (¬n = .none → Behind (HslZero n w s) y fun e s => (e = true → y = (.ok (.inr ()), s)) ∧ (¬e = true → ReadP o "update" w s y fun u s => On (w.ask "view[:size]" [v, n] s []) y fun x s => Called u [x] [] w s y fun _ s => y = (.ok (.inl ()), s)))
theorem hslFeed_iff {f o b v w _u s y} : HslFeed f o b v w _u s y ↔ Gives (hslFeed f o b v _u) w s y := by
  unfold HslFeed hslFeed; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => hslZero_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
structure HslFileBy where
  file : V
  digest : V
  size : Option V := none
/-- file_digest(fileobj, digest, /, *, _bufsize=2**18) (:216-261) -/
def hslFile (a : HslFileBy) : L V := do let z := dflt a.size (.int 262144); let o ← hslStart a.digest; let p ← tryA a.file "getbuffer"; optL p (fun _v => (do let u ← rd o "update"; let x ← me a.file "getbuffer" [] []; let _ ← app u [x] []; return o)) (do let b ← hslReads a.file; if b = true then do let b ← fn "bytearray" [z] []; let v ← fn "memoryview" [b] []; let _r ← loop (hslFeed a.file o b v) (); return o else do let t ← lift (repA a.file); fail (valueX (cs "'" ++ (t ++ cs "' is not a file-like object in binary reading mode."))))
def HslFile (a : HslFileBy) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.size (.int 262144) z → Behind (HslStart a.digest w s) y fun o s => Behind (TryA a.file "getbuffer" w s) y fun p s => (∀ _v, p = some _v → ReadP o "update" w s y fun u s => MethK a.file "getbuffer" [] [] w s y fun x s => Called u [x] [] w s y fun _ s => y = (.ok (o), s)) ∧ (p = none → Behind (HslReads a.file w s) y fun b s => (b = true → On (w.ask "bytearray" [z] s []) y fun b s => On (w.ask "memoryview" [b] s []) y fun v s => Behind (Runs (HslFeed a.file o b v w) () s) y fun _r s => y = (.ok (o), s)) ∧ (¬b = true → RepW w y .whole a.file s fun t s => y = (.error (valueX (cs "'" ++ (t ++ cs "' is not a file-like object in binary reading mode."))), s)))
theorem hslFile_iff {a w s y} : HslFile a w s y ↔ Gives (hslFile a) w s y := by
  unfold HslFile hslFile; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => hslStart_iff) fun _ _ => behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => hslReads_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := HslFeed _ _ _ _ w) (step := hslFeed _ _ _ _) fun _ _ _ => hslFeed_iff) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

