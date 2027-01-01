import PyLean.TextLibs.Dbm.Sqlite

/-! Lib/dbm/__init__.py, CPython 3.15.2: open() and whichdb(), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The globals _defaultmod, _modules and ndbm, which stand in the state as dbm._defaultmod, dbm._modules and dbm.ndbm -/
def gDbm (n : String) : M V := heldM ("dbm." ++ n) (noGlobalX n)
def GDbm {β : Type} (n : String) (_ : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s ("dbm." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y fun v => K v s
theorem gDbm_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GDbm n w s y K ↔ y = Then (gDbm n w s) k := held_iff fun _ => h _ _
def nowDbm (n : String) (v : V) (s : S) : S := s.put [(cs ("dbm." ++ n), v)]
def setDbm (n : String) (v : V) : M V := fun _ s => (.ok .none, nowDbm n v s)
/-- The global n is v now. -/
def PutDbm {β : Type} (n : String) (v : V) (_ : World) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K .none (nowDbm n v s)
theorem putDbm_iff {β : Type} {n v} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PutDbm n v w s y K ↔ y = Then (setDbm n v w s) k := h .none _

/-- `dbm.error[0]`, a class of its own under Exception -/
def dmwX (t : T) : X := builtinX "error" [] t
/-- One module is imported, and kept (:67-73). -/
def dmwLoad (name : V) : L Unit := do match ← tryL (α := V) (do let l ← lift (newOf [st "open"]); fn "__import__" [name] [(cs "fromlist", l)] >>= fun m => return m) ["ImportError"] with | .inl _e => (return ()) | .inr m => (do let d ← lift (gDbm "_defaultmod"); let d ← lift (truthM d); if d = true then do let q ← lift (gDbm "_modules"); let _ ← lift (itemSet q name m); return () else do let _ ← lift (setDbm "_defaultmod" m); let q ← lift (gDbm "_modules"); let _ ← lift (itemSet q name m); return ())
def DmwLoad (name : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R V => NewOf [st "open"] s z' fun l s => On (w.ask "__import__" [name] s [(cs "fromlist", l)]) z' fun m s => z' = (.ok (m), s)) ["ImportError"] y (fun _e s => y = (.ok (()), s)) (fun m s => GDbm "_defaultmod" w s y fun d s => Truth d w s y fun d s => (d = true → GDbm "_modules" w s y fun q s => ItemSet q name m w s y fun s => y = (.ok (()), s)) ∧ (¬d = true → PutDbm "_defaultmod" m w s y fun _ s => GDbm "_modules" w s y fun q s => ItemSet q name m w s y fun s => y = (.ok (()), s)))
theorem dmwLoad_iff {name w s y} : DmwLoad name w s y ↔ Gives (dmwLoad name) w s y := by
  unfold DmwLoad dmwLoad; exact caught_iff (fun _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => putDbm_iff h) fun _ _ => step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure))
/-- The modules are looked for (:65-75), unless this was done before. -/
def dmwFind (_u : Unit) : L Unit := do let d ← lift (gDbm "_defaultmod"); if d = .none then do let _ ← forL (V.list [st "dbm.sqlite3", st "dbm.gnu", st "dbm.ndbm", st "dbm.dumb"]) () fun _ name => (do let _ ← dmwLoad name; return () : L Unit); let d ← lift (gDbm "_defaultmod"); let d ← lift (truthM d); if d = true then return () else fail (builtinX "ImportError" [] (cs "no dbm clone found; tried ['dbm.sqlite3', 'dbm.gnu', 'dbm.ndbm', 'dbm.dumb']")) else return ()
def DmwFind (_u : Unit) (w : World) (s : S) (y : R Unit) : Prop := GDbm "_defaultmod" w s y fun d s => (d = .none → For (V.list [st "dbm.sqlite3", st "dbm.gnu", st "dbm.ndbm", st "dbm.dumb"]) () (fun _ name s z' => Behind (DmwLoad name w s) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => GDbm "_defaultmod" w s y fun d s => Truth d w s y fun d s => (d = true → y = (.ok (()), s)) ∧ (¬d = true → y = (.error (builtinX "ImportError" [] (cs "no dbm clone found; tried ['dbm.sqlite3', 'dbm.gnu', 'dbm.ndbm', 'dbm.dumb']")), s))) ∧ (¬d = .none → y = (.ok (()), s))
theorem dmwFind_iff {_u w s y} : DmwFind _u w s y ↔ Gives (dmwFind _u) w s y := by
  unfold DmwFind dmwFind; exact step_iff (fun _ h => gDbm_iff h) fun _ _ => gives_if (for_iff (fun _ _ _ _ => behind_iff (fun _ => dmwLoad_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_pure)
structure DmwOpenBy where
  file : V
  flag : Option V
  mode : Option V
/-- The module for a file that is not there (:81-86) -/
def dmwNew (flag : V) : L V := do let b ← lift (inM (st "c") flag); if b = true then lift (gDbm "_defaultmod") >>= fun d => return d else do let b ← lift (inM (st "n") flag); if b = true then lift (gDbm "_defaultmod") >>= fun d => return d else fail (dmwX (cs "db file doesn't exist; use 'c' or 'n' flag to create a new db"))
def DmwNew (flag : V) (w : World) (s : S) (y : R V) : Prop := InAt (st "c") flag w s y fun b s => (b = true → GDbm "_defaultmod" w s y fun d s => y = (.ok (d), s)) ∧ (¬b = true → InAt (st "n") flag w s y fun b s => (b = true → GDbm "_defaultmod" w s y fun d s => y = (.ok (d), s)) ∧ (¬b = true → y = (.error (dmwX (cs "db file doesn't exist; use 'c' or 'n' flag to create a new db")), s)))
theorem dmwNew_iff {flag w s y} : DmwNew flag w s y ↔ Gives (dmwNew flag) w s y := by
  unfold DmwNew dmwNew; exact step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => gDbm_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => gDbm_iff h) fun _ _ => gives_pure) (gives_raise))
/-- The module for what whichdb() gave (:79-94) -/
def dmwFor (r flag : V) : L V := do if r = .none then dmwNew flag else do let b ← lift (eqZ r (st "")); let b ← lift (truthM b); if b = true then fail (dmwX (cs "db type could not be determined")) else do let m ← lift (gDbm "_modules"); let b ← lift (inM r m); if b = true then do let m ← lift (gDbm "_modules"); lift (itemGet m r) >>= fun q => return q else do let t ← lift (fmtA r); fail (dmwX (cs "db type is " ++ (t ++ cs ", but the module is not available")))
def DmwFor (r flag : V) (w : World) (s : S) (y : R V) : Prop := (r = .none → DmwNew flag w s y) ∧ (¬r = .none → EqZ w y r (st "") s fun b s => Truth b w s y fun b s => (b = true → y = (.error (dmwX (cs "db type could not be determined")), s)) ∧ (¬b = true → GDbm "_modules" w s y fun m s => InAt r m w s y fun b s => (b = true → GDbm "_modules" w s y fun m s => ItemGet m r w s y fun q s => y = (.ok (q), s)) ∧ (¬b = true → FmtA r w s y fun t s => y = (.error (dmwX (cs "db type is " ++ (t ++ cs ", but the module is not available"))), s))))
theorem dmwFor_iff {r flag w s y} : DmwFor r flag w s y ↔ Gives (dmwFor r flag) w s y := by
  unfold DmwFor dmwFor; exact gives_if (dmwNew_iff) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)))
/-- `whichdb(file) if 'n' not in flag else None` -/
def dmwSeen (b : Bool) (file : V) : L V := do if b = true then return V.none else fn "whichdb" [file] [] >>= fun r => return r
def DmwSeen (b : Bool) (file : V) (w : World) (s : S) (y : R V) : Prop := (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → On (w.ask "whichdb" [file] s []) y fun r s => y = (.ok (r), s))
theorem dmwSeen_iff {b file w s y} : DmwSeen b file w s y ↔ Gives (dmwSeen b file) w s y := by
  unfold DmwSeen dmwSeen; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- open(file, flag='r', mode=0o666) (:53-95) -/
def dmwOpen (a : DmwOpenBy) : L V := do let f := dflt a.flag (st "r"); let m := dflt a.mode (.int 438); let _ ← dmwFind (); let b ← lift (inM (st "n") f); let r ← dmwSeen b a.file; let q ← dmwFor r f; me q "open" [a.file, f, m] [] >>= fun v => return v
def DmwOpen (a : DmwOpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.flag (st "r") f → ∀ m, Arg a.mode (.int 438) m → Behind (DmwFind () w s) y fun _ s => InAt (st "n") f w s y fun b s => Behind (DmwSeen b a.file w s) y fun r s => Behind (DmwFor r f w s) y fun q s => MethK q "open" [a.file, f, m] [] w s y fun v s => y = (.ok (v), s)
theorem dmwOpen_iff {a w s y} : DmwOpen a w s y ↔ Gives (dmwOpen a) w s y := by
  unfold DmwOpen dmwOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => dmwFind_iff) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => behind_iff (fun _ => dmwSeen_iff) fun _ _ => behind_iff (fun _ => dmwFor_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- The file whose name ends with t is opened and closed. -/
def dmwTry (k : Names) (n : V) (t : String) : L V := do let n ← lift (plusM "+" n (bytesV (cs t))); let f ← fn "io.open" [n, st "rb"] k; let _ ← me f "close" [] k; return V.none
def DmwTry (k : Names) (n : V) (t : String) (w : World) (s : S) (y : R V) : Prop := PlusAt "+" n (bytesV (cs t)) w s y fun n s => On (w.ask "io.open" [n, st "rb"] s k) y fun f s => MethK f "close" [] k w s y fun _ s => y = (.ok (V.none), s)
theorem dmwTry_iff {k n t w s y} : DmwTry k n t w s y ↔ Gives (dmwTry k n t) w s y := by
  unfold DmwTry dmwTry; exact step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The except clause (:122-133), which handles e; None: the search goes on. -/
def dmwBsd (e : X) (n : V) : L V := do match ← tryL (α := V) (do let _ ← dmwTry (handling e) n ".db"; let d ← lift (gDbm "ndbm"); if d = .none then return V.none else do let d ← lift (gDbm "ndbm"); let d ← me d "open" [n] (handling e); let _ ← me d "close" [] (handling e); return st "dbm.ndbm") ["OSError"] with | .inl _e => (return V.none) | .inr v => (return v)
def DmwBsd (e : X) (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (DmwTry (handling e) n ".db" w s) z' fun _ s => GDbm "ndbm" w s z' fun d s => (d = .none → z' = (.ok (V.none), s)) ∧ (¬d = .none → GDbm "ndbm" w s z' fun d s => MethK d "open" [n] (handling e) w s z' fun d s => MethK d "close" [] (handling e) w s z' fun _ s => z' = (.ok (st "dbm.ndbm"), s))) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem dmwBsd_iff {e n w s y} : DmwBsd e n w s y ↔ Gives (dmwBsd e n) w s y := by
  unfold DmwBsd dmwBsd; exact caught_iff (fun _ => behind_iff (fun _ => dmwTry_iff) fun _ _ => step_iff (fun _ h => gDbm_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => gDbm_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- (:113-133) -/
def dmwNdbm (n : V) : L V := do match ← tryL (α := V) (do let _ ← dmwTry [] n ".pag"; let _ ← dmwTry [] n ".dir"; return st "dbm.ndbm") ["OSError"] with | .inl e => (dmwBsd e n) | .inr v => (return v)
def DmwNdbm (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (DmwTry [] n ".pag" w s) z' fun _ s => Behind (DmwTry [] n ".dir" w s) z' fun _ s => z' = (.ok (st "dbm.ndbm"), s)) ["OSError"] y (fun e s => DmwBsd e n w s y) (fun v s => y = (.ok (v), s))
theorem dmwNdbm_iff {n w s y} : DmwNdbm n w s y ↔ Gives (dmwNdbm n) w s y := by
  unfold DmwNdbm dmwNdbm; exact caught_iff (fun _ => behind_iff (fun _ => dmwTry_iff) fun _ _ => behind_iff (fun _ => dmwTry_iff) fun _ _ => gives_pure) (fun _ _ => dmwBsd_iff) (fun _ _ => gives_pure)
/-- `c in (b"'", b'"')` -/
def dmwIsQuote (c : V) : L Bool := do let b ← lift (eqZ c (bytesV [39])); let b ← lift (truthM b); if b = true then return true else do let b ← lift (eqZ c (bytesV [34])); lift (truthM b) >>= fun b => return b
def DmwIsQuote (c : V) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y c (bytesV [39]) s fun b s => Truth b w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → EqZ w y c (bytesV [34]) s fun b s => Truth b w s y fun b s => y = (.ok (b), s))
theorem dmwIsQuote_iff {c w s y} : DmwIsQuote c w s y ↔ Gives (dmwIsQuote c) w s y := by
  unfold DmwIsQuote dmwIsQuote; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- The first byte of the directory file is a quote (:144-148). -/
def dmwQuote (f : V) : L V := do match ← tryL (α := V) (do let c ← me f "read" [.int 1] []; let b ← dmwIsQuote c; return (if b = true then st "dbm.dumb" else .none)) ["BaseException"] with | .inl e => (do let _ ← me f "close" [] (handling e); fail e) | .inr v => (do let _ ← me f "close" [] []; return v)
def DmwQuote (f : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK f "read" [.int 1] [] w s z' fun c s => Behind (DmwIsQuote c w s) z' fun b s => z' = (.ok ((if b = true then st "dbm.dumb" else .none)), s)) ["BaseException"] y (fun e s => MethK f "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun v s => MethK f "close" [] [] w s y fun _ s => y = (.ok (v), s))
theorem dmwQuote_iff {f w s y} : DmwQuote f w s y ↔ Gives (dmwQuote f) w s y := by
  unfold DmwQuote dmwQuote; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => dmwIsQuote_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- (:136-150) -/
def dmwDumb (n : V) : L V := do match ← tryL (α := V) (do let p ← lift (plusM "+" n (bytesV (cs ".dat"))); let _ ← fn "os.stat" [p] []; let p ← lift (plusM "+" n (bytesV (cs ".dir"))); let q ← fn "os.stat" [p] []; let z ← rd q "st_size"; let b ← lift (eqNum z 0); let b ← lift (truthM b); if b = true then return st "dbm.dumb" else do let p ← lift (plusM "+" n (bytesV (cs ".dir"))); let f ← fn "io.open" [p, st "rb"] []; dmwQuote f >>= fun v => return v) ["OSError"] with | .inl _e => (return V.none) | .inr v => (return v)
def DmwDumb (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => PlusAt "+" n (bytesV (cs ".dat")) w s z' fun p s => On (w.ask "os.stat" [p] s []) z' fun _ s => PlusAt "+" n (bytesV (cs ".dir")) w s z' fun p s => On (w.ask "os.stat" [p] s []) z' fun q s => ReadP q "st_size" w s z' fun z s => EqNum z 0 w s z' fun b s => Truth b w s z' fun b s => (b = true → z' = (.ok (st "dbm.dumb"), s)) ∧ (¬b = true → PlusAt "+" n (bytesV (cs ".dir")) w s z' fun p s => On (w.ask "io.open" [p, st "rb"] s []) z' fun f s => Behind (DmwQuote f w s) z' fun v s => z' = (.ok (v), s))) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem dmwDumb_iff {n w s y} : DmwDumb n w s y ↔ Gives (dmwDumb n) w s y := by
  unfold DmwDumb dmwDumb; exact caught_iff (fun _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => dmwQuote_iff) fun _ _ => gives_pure)) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- What the first 16 bytes of a file say (:161-189): four bytes are an int of 32 bits with the low byte first. -/
def dmwMagic (t : T) : V := if t.length < 4 then st "" else if t = cs "SQLite format 3" ++ [0] then st "dbm.sqlite3" else
  let n := t.getD 0 0 + 256 * t.getD 1 0 + 65536 * t.getD 2 0 + 16777216 * t.getD 3 0
  if n = 0x13579ace ∨ n = 0x13579acd ∨ n = 0x13579acf then st "dbm.gnu" else st ""
/-- The same, for the bytes a, b, c, d, ...: 0x13579acd to 0x13579acf are CD 9A 57 13, CE 9A 57 13 and CF 9A 57 13 in a file. -/
def DmwMagic (t : T) (v : V) : Prop := (t.length < 4 → v = st "") ∧ (t = cs "SQLite format 3" ++ [0] → v = st "dbm.sqlite3") ∧
  (∀ a b c d r, t = a :: b :: c :: d :: r → ¬t = cs "SQLite format 3" ++ [0] → (a + 256 * b + 65536 * c + 16777216 * d ∈ [0x13579ace, 0x13579acd, 0x13579acf] → v = st "dbm.gnu") ∧
    (¬a + 256 * b + 65536 * c + 16777216 * d ∈ [0x13579ace, 0x13579acd, 0x13579acf] → v = st ""))
theorem dmwMagic_iff {t v} : DmwMagic t v ↔ v = dmwMagic t := by
  have len : (cs "SQLite format 3" ++ [0]).length = 16 := by decide
  unfold DmwMagic dmwMagic
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  iterate 4 (constructor
             · intro h; exact h.1 (by simp)
             · intro h; refine ⟨fun _ => by simpa using h, fun e => ?_, fun _ _ _ _ _ e => by cases e⟩; have := congrArg List.length e; rw [len] at this; simp at this)
  rw [if_neg (by simp)]
  by_cases q : a :: b :: c :: d :: r = cs "SQLite format 3" ++ [0]
  · rw [if_pos q]; exact ⟨fun h => h.2.1 q, fun h => ⟨fun e => by simp at e; omega, fun _ => h, fun _ _ _ _ _ _ n => absurd q n⟩⟩
  · rw [if_neg q]; simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases m : a + 256 * b + 65536 * c + 16777216 * d = 0x13579ace ∨ a + 256 * b + 65536 * c + 16777216 * d = 0x13579acd ∨ a + 256 * b + 65536 * c + 16777216 * d = 0x13579acf
    · rw [if_pos m]; exact ⟨fun h => (h.2.2 a b c d r rfl q).1 (by simpa using m), fun h => ⟨fun e => by simp at e; omega, fun e => absurd e q, fun _ _ _ _ _ e _ => by cases e; exact ⟨fun _ => h, fun n => absurd (by simpa using m) n⟩⟩⟩
    · rw [if_neg m]; exact ⟨fun h => (h.2.2 a b c d r rfl q).2 (by simpa using m), fun h => ⟨fun e => by simp at e; omega, fun e => absurd e q, fun _ _ _ _ _ e _ => by cases e; exact ⟨fun n => absurd (by simpa using n) m, fun _ => h⟩⟩⟩
/-- `with f: s16 = f.read(16)`, and what the bytes say (:158-189) -/
def dmwHead (f : V) : L V := do let h ← Cs.withV f (fun _g => (me f "read" [.int 16] [] >>= fun h => return h : L V)); optL (rawIn h) (fun t => (do let v := dmwMagic t; return v)) (fail badShape)
def DmwHead (f : V) (w : World) (s : S) (y : R V) : Prop := Behind (fun z => Cs.WithV f (fun _g s z' => MethK f "read" [.int 16] [] w s z' fun h s => z' = (.ok (h), s)) w s z) y fun h s => (∀ t, (rawIn h) = some t → ∀ v, DmwMagic t v → y = (.ok (v), s)) ∧ ((rawIn h) = none → y = (.error badShape, s))
theorem dmwHead_iff {f w s y} : DmwHead f w s y ↔ Gives (dmwHead f) w s y := by
  unfold DmwHead dmwHead; exact behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => optL_iff (fun _ => (one_iff fun _ => dmwMagic_iff).trans (gives_pure)) (gives_raise)
/-- (:153-189) -/
def dmwRest (n : V) : L V := do match ← tryL (α := V) (fn "io.open" [n, st "rb"] [] >>= fun f => return f) ["OSError"] with | .inl _e => (return V.none) | .inr f => (dmwHead f)
def DmwRest (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "io.open" [n, st "rb"] s []) z' fun f s => z' = (.ok (f), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun f s => DmwHead f w s y)
theorem dmwRest_iff {n w s y} : DmwRest n w s y ↔ Gives (dmwRest n) w s y := by
  unfold DmwRest dmwRest; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => dmwHead_iff)
/-- whichdb(filename) (:98-189) -/
def dmwWhich (n : V) : L V := do let n ← fn "os.fsencode" [n] []; let v ← dmwNdbm n; if v = .none then do let v ← dmwDumb n; if v = .none then dmwRest n else return v else return v
def DmwWhich (n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.fsencode" [n] s []) y fun n s => Behind (DmwNdbm n w s) y fun v s => (v = .none → Behind (DmwDumb n w s) y fun v s => (v = .none → DmwRest n w s y) ∧ (¬v = .none → y = (.ok (v), s))) ∧ (¬v = .none → y = (.ok (v), s))
theorem dmwWhich_iff {n w s y} : DmwWhich n w s y ↔ Gives (dmwWhich n) w s y := by
  unfold DmwWhich dmwWhich; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => dmwNdbm_iff) fun _ _ => gives_if (behind_iff (fun _ => dmwDumb_iff) fun _ _ => gives_if (dmwRest_iff) (gives_pure)) (gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

