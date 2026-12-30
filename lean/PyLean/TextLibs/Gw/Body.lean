import PyLean.TextLibs.Sc.Body

/-! Lib/getpass.py: the reading of a password without echo, the editor of the line, and getuser -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

/-! ### What the functions share -/
/-- One step of a proof as `wb1`, with the clauses that it does not know -/
macro "gw1" : tactic => `(tactic| first | wb1 | ((try simp only [bind_run]); refine strN_iff fun _ _ => ?_))
macro "gw" : tactic => `(tactic| repeat' gw1)
def interrupt : X := ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
def eofX : X := builtinX "EOFError" []
def assertX : X := builtinX "AssertionError" []
/-- `termios.n`, a name that a system may not have -/
def term (n : String) : M V := fun _ s => match s.attrs (cs ("termios." ++ n)) with | some v => (.ok v, s) | none => (.error (builtinX "AttributeError" [] (cs ("module 'termios' has no attribute '" ++ n ++ "'"))), s)
def Term (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs ("termios." ++ n))) (fun v => y = (.ok v, s)) (y = (.error (builtinX "AttributeError" [] (cs ("module 'termios' has no attribute '" ++ n ++ "'"))), s))
theorem term_iff {n w s y} : Term n w s y ↔ y = term n w s := by
  unfold Term term; cases s.attrs (cs ("termios." ++ n)) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- A number that is not negative, such as a set of flags -/
def bitsOf (v : V) : Option Nat := match v with | .int (.ofNat n) => some n | _ => none
/-- `a & ~m`: the bits of a that m does not have -/
def clearBits (a m : Nat) : Nat := a ^^^ (a &&& m)
def Without (a m r : Nat) : Prop := ∀ i, r.testBit i = (a.testBit i && !m.testBit i)
theorem clearBits_iff {a m r} : Without a m r ↔ r = clearBits a m := by
  have h : ∀ i, (clearBits a m).testBit i = (a.testBit i && !m.testBit i) := fun i => by
    unfold clearBits; rw [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases m.testBit i <;> rfl
  exact ⟨fun q => Nat.eq_of_testBit_eq fun i => (q i).trans (h i).symm, fun q i => by rw [q]; exact h i⟩
/-- `new[3] &= ~termios.n`: the fourth member of the list -/
def clearAt (n : String) (l : List V) : M (List V) := onSome l[3]? (fun x => do
  let m ← term n
  onSome (bitsOf x) (fun a => onSome (bitsOf m) (fun b => return l.set 3 (.int (clearBits a b))) (raise badShape)) (raise badShape)) (raise (rangeX "list"))
def ClearAt (n : String) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := OnSome l[3]? (fun x => Got (Term n w s) y fun m s => OnSome (bitsOf x) (fun a => OnSome (bitsOf m) (fun b => ∀ r, Without a b r → y = (.ok (l.set 3 (.int r)), s)) (y = (.error badShape, s))) (y = (.error badShape, s))) (y = (.error (rangeX "list"), s))
theorem clearAt_iff {n l w s y} : ClearAt n l w s y ↔ y = clearAt n l w s := by
  unfold ClearAt clearAt; simp only [clearBits_iff, forall_eq]; gw
/-! ### _get_terminal_ctrl_chars (:44-65) -/
/-- _POSIX_CTRL_CHARS (:30-41) -/
def posixKeys : List (V × V) := [(st "BS", .str [8]), (st "ERASE", .str [127]), (st "KILL", .str [21]), (st "WERASE", .str [23]), (st "LNEXT", .str [22]), (st "EOF", .str [4]), (st "INTR", .str [3]), (st "SOH", .str [1]), (st "ENQ", .str [5]), (st "VT", .str [11])]
/-- `c.decode('latin-1')`: the bytes are the code points. -/
def latin (c : V) : M V := onSome (rawOf c) (fun t => return .str t) (method "decode" c [st "latin-1"])
def Latin (c : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf c) (fun t => y = (.ok (.str t), s)) (Method "decode" c [st "latin-1"] [] w s y)
theorem latin_iff {c w s y} : Latin c w s y ↔ y = latin c w s := by unfold Latin latin; gw
/-- `for name in l: ...`: the character of the terminal in the place of the usual one, where the list cc is long enough; the dict is a new one. -/
def caps (cc : V) : List String → List (V × V) → M V
  | [], d => Sc.newDict d
  | n :: l, d => do
    let k ← term ("V" ++ n)
    let m ← lenM cc
    let b ← cmpM .lt k m
    ifV b (do let c ← itemOf cc k; let t ← latin c; caps cc l (storeBy (fun q => decide (q = st n)) (st n) t d)) (caps cc l d)
def Caps (cc : V) (w : World) (y : R V) : List String → List (V × V) → S → Prop
  | [], d, s => Sc.NewDict d w s y
  | n :: l, d, s => Got (Term ("V" ++ n) w s) y fun k s => Got (LenAt cc w s) y fun m s => Got (CmpAt .lt k m w s) y fun b s => IfV b w s y
      (fun s => Got (ItemOfAt cc k w s) y fun c s => Got (Latin c w s) y fun t s => ∀ r, StoreBy (· = st n) d (st n) t r → Caps cc w y l r s) (Caps cc w y l d ·)
theorem caps_iff {cc w y} : ∀ l d s, Caps cc w y l d s ↔ y = caps cc l d w s
  | [], _, _ => Sc.newDict_iff
  | n :: l, d, s => by
    unfold Caps caps; simp only [bind_run]
    refine got_iff (fun _ => term_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => caps_iff l d _
    simp only [bind_run]
    refine got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => latin_iff) fun t _ => ?_
    simp only [storeBy_iff (P := (· = st n)) (b := fun q => decide (q = st n)) (fun _ => decide_eq_true_iff.symm), forall_eq]
    exact caps_iff l _ _
def capsAll (cc : V) : M V := caps cc ["ERASE", "KILL", "WERASE", "LNEXT", "EOF", "INTR"] posixKeys
def CapsAll (cc : V) (w : World) (s : S) (y : R V) : Prop := Caps cc w y ["ERASE", "KILL", "WERASE", "LNEXT", "EOF", "INTR"] [(st "BS", .str [8]), (st "ERASE", .str [127]), (st "KILL", .str [21]), (st "WERASE", .str [23]), (st "LNEXT", .str [22]), (st "EOF", .str [4]), (st "INTR", .str [3]), (st "SOH", .str [1]), (st "ENQ", .str [5]), (st "VT", .str [11])] s
theorem capsAll_iff {cc w s y} : CapsAll cc w s y ↔ y = capsAll cc w s := caps_iff _ _ _
/-- A new dict of the ten names: the usual characters, and in the place of six of them those of the terminal -/
def ctrlChars (fd : V) : M V := do
  let r ← tryX (do let old ← call "termios.tcgetattr" [fd]; let cc ← itemOf old (.int 6); return some cc) ["termios.error", "OSError"] (fun _ => return none)
  onSome r (fun cc => capsAll cc) (Sc.newDict posixKeys)
def CtrlCharsAt (fd : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (fun x' : R (Option V) => On (w.ask "termios.tcgetattr" [fd] s) x' fun old s =>
  Got (ItemOfAt old (.int 6) w s) x' fun cc s =>
  x' = (.ok (some cc), s)) ["termios.error", "OSError"] z (fun _ s => z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun r s =>
  OnSome r (fun cc => CapsAll cc w s y) (Sc.NewDict posixKeys w s y)
theorem ctrlChars_iff {fd : V} {w s y} : CtrlCharsAt fd w s y ↔ y = ctrlChars fd w s := by
  unfold CtrlCharsAt ctrlChars; rw [bind_run]
  refine got_iff (fun _ => by gw) fun _ _ => onSome_iff (fun _ => capsAll_iff) Sc.newDict_iff

/-! ### unix_getpass (:68-153) -/
/-- What the first part leaves behind: fd (None when there is none to control), passwd, input and stream -/
structure Got4 where
  fd : V
  passwd : V
  input : V
  stream : V
/-- The terminal itself, for reading and writing; the stack closes both files. -/
def openTty (c stream : V) : M (Got4) := do
  let fl ← glob "os.O_RDWR"
  let no ← glob "os.O_NOCTTY"
  onSome (bitsOf fl) (fun a => onSome (bitsOf no) (fun b => (do let fd ← call "os.open" [st "/dev/tty", .int (a ||| b)]; let tty ← call "io.FileIO" [fd, st "w+"]; let _ ← method "enter_context" c [tty]; let i ← call "io.TextIOWrapper" [tty]; let _ ← method "enter_context" c [i]; let o ← ifV stream (return stream) (return i); return (⟨fd, .none, i, o⟩ : Got4))) (raise badShape)) (raise badShape)
def OpenTty  (c stream : V) (w : World) (s : S) (y : R (Got4)) : Prop := Glob s "os.O_RDWR" y fun fl =>
  Glob s "os.O_NOCTTY" y fun no =>
  OnSome (bitsOf fl) (fun a => OnSome (bitsOf no) (fun b => On (w.ask "os.open" [st "/dev/tty", .int (a ||| b)] s) y fun fd s =>
  On (w.ask "io.FileIO" [fd, st "w+"] s) y fun tty s =>
  Got (Method "enter_context" c [tty] [] w s) y fun _ s =>
  On (w.ask "io.TextIOWrapper" [tty] s) y fun i s =>
  Got (Method "enter_context" c [i] [] w s) y fun _ s =>
  Got (fun z => IfV stream w s z (fun s => z = (.ok stream, s)) fun s => z = (.ok i, s)) y fun o s =>
  y = (.ok (⟨fd, .none, i, o⟩ : Got4), s)) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem openTty_iff {c stream : V} {w s y} : OpenTty  c stream w s y ↔ y = openTty c stream w s := by
  unfold OpenTty  openTty
  gw
def glob' (n : String) : M V := glob n
def Glob' (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs n)) (fun v => y = (.ok v, s)) (y = (.error badShape, s))
theorem glob'_iff {n w s y} : Glob' n w s y ↔ y = glob' n w s := by
  unfold Glob' glob' glob; cases s.attrs (cs n) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- Without a terminal: the descriptor of stdin, or the answer of fallback_getpass when it has none -/
def useStdin (c prompt stream : V) : M (Got4) := do
  let _ ← method "close" c []
  let q ← tryX (do let i ← glob "sys.stdin"; let fd ← method "fileno" i []; return (fd, V.none)) ["AttributeError", "ValueError"] (fun _ => (do let p ← call "fallback_getpass" [prompt, stream]; return (V.none, p)))
  let i ← glob "sys.stdin"
  let o ← ifV stream (return stream) (glob' "sys.stderr")
  return (⟨q.1, q.2, i, o⟩ : Got4)
def UseStdin  (c prompt stream : V) (w : World) (s : S) (y : R (Got4)) : Prop := Got (Method "close" c [] [] w s) y fun _ s =>
  Got (fun z => Tried (fun x' : R (V × V) => Glob s "sys.stdin" x' fun i =>
  Got (Method "fileno" i [] [] w s) x' fun fd s =>
  x' = (.ok (fd, V.none), s)) ["AttributeError", "ValueError"] z (fun _ s => On (w.ask "fallback_getpass" [prompt, stream] s) z fun p s =>
  z = (.ok (V.none, p), s)) fun v s => z = (.ok v, s)) y fun q s =>
  Glob s "sys.stdin" y fun i =>
  Got (fun z => IfV stream w s z (fun s => z = (.ok stream, s)) fun s => Glob' "sys.stderr" w s z) y fun o s =>
  y = (.ok (⟨q.1, q.2, i, o⟩ : Got4), s)
theorem useStdin_iff {c prompt stream : V} {w s y} : UseStdin  c prompt stream w s y ↔ y = useStdin c prompt stream w s := by
  unfold UseStdin  useStdin
  gw
/-- `try: tcsetattr(new); passwd = _raw_input(...) finally: tcsetattr(old); stream.flush()`: the password with the termios.error that came after it, if one did. Any other exception goes on, and one of the finally takes the place of that of the body. -/
def readBack (fd flags new old stream : V) (raw : M V) : M (V × Option X) := fun w s =>
  let back : S → R V := fun s => Then (w.ask "termios.tcsetattr" [fd, flags, old] s) fun _ s => method "flush" stream [] [] w s
  match Then (w.ask "termios.tcsetattr" [fd, flags, new] s) (fun _ s => raw w s) with
  | (.ok p, s) => Else (back s) ["termios.error"] (fun e s => (.ok (p, some e), s)) fun _ s => (.ok (p, none), s)
  | (.error e, s) => Then (back s) fun _ s => (.error e, s)
def ReadBack (fd flags new old stream : V) (Raw : S → R V → Prop) (w : World) (s : S) (y : R (V × Option X)) : Prop :=
  let Back (s : S) (z : R V) : Prop := On (w.ask "termios.tcsetattr" [fd, flags, old] s) z fun _ s => Method "flush" stream [] [] w s z
  ∀ z : R V, On (w.ask "termios.tcsetattr" [fd, flags, new] s) z (fun _ s => Raw s z) →
    (∀ p s, z = (.ok p, s) → Tried (Back s) ["termios.error"] y (fun e s => y = (.ok (p, some e), s)) fun _ s => y = (.ok (p, none), s)) ∧ ∀ e s, z = (.error e, s) → Got (Back s) y fun _ s => y = (.error e, s)
theorem readBack_iff {fd fl new old o Raw raw w s y} (h : ∀ s z, Raw s z ↔ z = raw w s) : ReadBack fd fl new old o Raw w s y ↔ y = readBack fd fl new old o raw w s := by
  unfold ReadBack readBack; dsimp only
  have e : ∀ z : R V, On (w.ask "termios.tcsetattr" [fd, fl, new] s) z (fun _ s => Raw s z) ↔ z = Then (w.ask "termios.tcsetattr" [fd, fl, new] s) fun _ s => raw w s := fun z => on_iff fun _ _ => h _ _
  have b : ∀ s (z : R V), (On (w.ask "termios.tcsetattr" [fd, fl, old] s) z fun _ s => Method "flush" o [] [] w s z) ↔ z = Then (w.ask "termios.tcsetattr" [fd, fl, old] s) fun _ s => method "flush" o [] [] w s := fun s z => on_iff fun _ _ => method_iff
  simp only [e, forall_eq]
  rcases Then (w.ask "termios.tcsetattr" [fd, fl, new] s) (fun _ s => raw w s) with ⟨x | p, s'⟩
  · refine Iff.trans ⟨fun q => q.2 x s' rfl, fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact q)⟩⟩ (got_iff (b s') fun _ _ => Iff.rfl)
  · exact Iff.trans ⟨fun q => q.1 p s' rfl, fun q => ⟨fun _ _ h => (by cases h; exact q), fun _ _ h => by cases h⟩⟩ (tried_iff (b s') (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
/-- The flags of tcsetattr: TCSAFLUSH, and TCSASOFT where there is one -/
def softly : M V := do
  let a ← term "TCSAFLUSH"
  fun _ s => match s.attrs (cs "termios.TCSASOFT") with
    | none => (.ok a, s)
    | some b => match bitsOf a, bitsOf b with | some a, some b => (.ok (.int (a ||| b : Nat)), s) | _, _ => (.error badShape, s)
def Softly (w : World) (s : S) (y : R V) : Prop := Got (Term "TCSAFLUSH" w s) y fun a s => (s.attrs (cs "termios.TCSASOFT") = none → y = (.ok a, s)) ∧ ∀ b, s.attrs (cs "termios.TCSASOFT") = some b →
  (∀ i j, bitsOf a = some i → bitsOf b = some j → y = (.ok (.int (i ||| j : Nat)), s)) ∧ (bitsOf a = none ∨ bitsOf b = none → y = (.error badShape, s))
theorem softly_iff {w s y} : Softly w s y ↔ y = softly w s := by
  unfold Softly softly; rw [bind_run]
  refine got_iff (fun _ => term_iff) fun a s => ?_
  cases s.attrs (cs "termios.TCSASOFT") with
  | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
  | some b =>
    refine Iff.trans ⟨fun q => q.2 b rfl, fun q => ⟨fun e => (by cases e), fun _ e => by cases e; exact q⟩⟩ ?_
    dsimp only
    cases bitsOf a <;> cases bitsOf b <;> simp
def readRaw (fd fl : V) (new l : List V) (old prompt echo t : V) (g : Got4) : M (V × Option X) := if l = [] then raise badShape else readBack fd fl (V.list new) old g.stream (call "_raw_input" [prompt, g.stream] [(cs "input", g.input), (cs "echo_char", echo), (cs "term_ctrl_chars", t)])
def ReadRaw (fd fl : V) (new l : List V) (old prompt echo t : V) (g : Got4) (w : World) (s : S) (y : R (V × Option X)) : Prop := (l = [] → y = (.error badShape, s)) ∧ (¬l = [] →
  ReadBack fd fl (V.list new) old g.stream (fun s z => z = w.ask "_raw_input" [prompt, g.stream] s [(cs "input", g.input), (cs "echo_char", echo), (cs "term_ctrl_chars", t)]) w s y)
theorem readRaw_iff {fd fl new l old p e t g w s y} : ReadRaw fd fl new l old p e t g w s y ↔ y = readRaw fd fl new l old p e t g w s := by
  unfold ReadRaw readRaw; rw [ite_run]; exact if_iff Iff.rfl (readBack_iff fun _ _ => Iff.rfl)
/-- The echo is turned off on fd while the password is read. A termios.error behind a password goes on; one before it leads to fallback_getpass, after the files are closed that are not the stream. -/
def quietly (c fd prompt echo : V) (g : Got4) : M V := do
  let r ← tryX (do let old ← call "termios.tcgetattr" [fd]; onSome (listOf old) (fun l => (do let new ← clearAt "ECHO" l; let q ← ifV echo (do let new ← clearAt "ICANON" new; let new ← clearAt "IEXTEN" new; let t ← call "_get_terminal_ctrl_chars" [fd]; return (new, t)) (return (new, V.none)); let fl ← softly; readRaw fd fl q.1 l old prompt echo q.2 g)) (raise badShape)) ["termios.error"] (fun e => return (V.none, some e))
  onSome r.2 (fun e => if r.1 ≠ .none then raise e else (do let _ ← (if g.stream ≠ g.input then method "close" c [] else return .none); call "fallback_getpass" [prompt, g.stream])) (return r.1)
def Quietly  (c fd prompt echo : V) (g : Got4) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (fun x' : R (V × Option X) => On (w.ask "termios.tcgetattr" [fd] s) x' fun old s =>
  OnSome (listOf old) (fun l => Got (ClearAt "ECHO" l w s) x' fun new s =>
  Got (fun z'' => IfV echo w s z'' (fun s => Got (ClearAt "ICANON" new w s) z'' fun new s =>
  Got (ClearAt "IEXTEN" new w s) z'' fun new s =>
  On (w.ask "_get_terminal_ctrl_chars" [fd] s) z'' fun t s =>
  z'' = (.ok (new, t), s)) fun s => z'' = (.ok (new, V.none), s)) x' fun q s =>
  Got (Softly w s) x' fun fl s =>
  ReadRaw fd fl q.1 l old prompt echo q.2 g w s x') (x' = (.error badShape, s))) ["termios.error"] z (fun e s => z = (.ok (V.none, some e), s)) fun v s => z = (.ok v, s)) y fun r s =>
  OnSome r.2 (fun e => (r.1 ≠ .none → y = (.error e, s)) ∧ (¬(r.1 ≠ .none) → Got (fun z => (g.stream ≠ g.input → Method "close" c [] [] w s z) ∧ (¬(g.stream ≠ g.input) → z = (.ok .none, s))) y fun _ s =>
  y = w.ask "fallback_getpass" [prompt, g.stream] s)) (y = (.ok r.1, s))
theorem quietly_iff {c fd prompt echo : V} {g : Got4} {w s y} : Quietly  c fd prompt echo g w s y ↔ y = quietly c fd prompt echo g w s := by
  unfold Quietly  quietly
  gw
/-- The echo character is checked, the terminal or else stdin is taken, the password is read with the echo off, and a newline is written; all in the with statement of the stack. -/
def unixGet (prompt0 stream0 echo0 : O) : M V := do
  let prompt := dflt prompt0 (st "Password: ")
  let stream := dflt stream0 .none
  let echo := dflt echo0 .none
  let _ ← call "_check_echo_char" [echo]
  let k ← call "contextlib.ExitStack" []
  withM (return .none) k (fun c => (do let g ← tryX (openTty c stream) ["OSError"] (fun _ => useStdin c prompt stream); let p ← (if g.fd ≠ .none then quietly c g.fd prompt echo g else return g.passwd); let _ ← method "write" g.stream [st "\n"]; return p))
def UnixGetAt (prompt0 stream0 echo0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prompt, Arg prompt0 (st "Password: ") prompt → ∀ stream, Arg stream0 .none stream → ∀ echo, Arg echo0 .none echo → On (w.ask "_check_echo_char" [echo] s) y fun _ s =>
  On (w.ask "contextlib.ExitStack" [] s) y fun k s =>
  WithM (fun s x => x = (.ok .none, s)) k (fun c s x => Got (fun z' => Tried (fun x'' : R (Got4) => OpenTty c stream w s x'') ["OSError"] z' (fun _ s => UseStdin c prompt stream w s z') fun v s => z' = (.ok v, s)) x fun g s =>
  Got (fun z' => (g.fd ≠ .none → Quietly c g.fd prompt echo g w s z') ∧ (¬(g.fd ≠ .none) → z' = (.ok g.passwd, s))) x fun p s =>
  Got (Method "write" g.stream [st "\n"] [] w s) x fun _ s =>
  x = (.ok p, s)) w s y
theorem unixGet_iff {prompt0 stream0 echo0 : O} {w s y} : UnixGetAt prompt0 stream0 echo0 w s y ↔ y = unixGet prompt0 stream0 echo0 w s := by
  unfold UnixGetAt unixGet; simp only [arg_all]
  gw

/-! ### win_getpass (:156-183) -/
/-- `for c in l: msvcrt.putwch(c)` -/
def putAll : List V → M V | [] => return .none | c :: l => do let _ ← call "msvcrt.putwch" [c]; putAll l
def PutAll (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | c :: l, s => On (w.ask "msvcrt.putwch" [c] s) y fun _ s => PutAll w y l s
theorem putAll_iff {w y} : ∀ l s, PutAll w y l s ↔ y = putAll l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold PutAll putAll; rw [bind_run]; exact on_iff fun _ _ => putAll_iff l _
/-- Key by key, until \r or \n; pw is what was typed before. -/
def keys (echo : V) : Nat → T → M V
  | 0, _ => raise fuelX
  | n + 1, pw => do
    let c ← call "msvcrt.getwch"
    onSome (textOf c) (fun t =>
      if t = [13] ∨ t = [10] then return .str pw else if t = [3] then raise interrupt else if t = [8] then do
        let _ ← ifV echo (if pw = [] then return .none else putAll [.str [8], st " ", .str [8]]) (return .none)
        keys echo n pw.dropLast
      else do
        let _ ← ifV echo (call "msvcrt.putwch" [echo]) (return .none)
        keys echo n (pw ++ t)) (raise badShape)
def Keys (echo : V) (w : World) (y : R V) : Nat → T → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, pw, s => On (w.ask "msvcrt.getwch" [] s) y fun c s => OnSome (textOf c) (fun t => (t = [13] ∨ t = [10] → y = (.ok (.str pw), s)) ∧ (¬(t = [13] ∨ t = [10]) → (t = [3] → y = (.error interrupt, s)) ∧ (¬t = [3] →
      (t = [8] → Got (fun z => IfV echo w s z (fun s => (pw = [] → z = (.ok .none, s)) ∧ (¬pw = [] → PutAll w z [.str [8], st " ", .str [8]] s)) fun s => z = (.ok .none, s)) y fun _ s => Keys echo w y n pw.dropLast s) ∧
      (¬t = [8] → Got (fun z => IfV echo w s z (fun s => z = w.ask "msvcrt.putwch" [echo] s) fun s => z = (.ok .none, s)) y fun _ s => Keys echo w y n (pw ++ t) s)))) (y = (.error badShape, s))
theorem keys_iff {e w y} : ∀ n pw s, Keys e w y n pw s ↔ y = keys e n pw w s
  | 0, _, _ => Iff.rfl
  | n + 1, pw, s => by
    unfold Keys keys; rw [bind_run]
    refine on_iff fun _ _ => onSome_iff (fun t => ?_) Iff.rfl
    simp only [ite_run, bind_run]
    refine if_iff Iff.rfl (if_iff Iff.rfl (if_iff ?_ ?_))
    · exact got_iff (fun _ => ifV_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (putAll_iff _ _)) fun _ => Iff.rfl) fun _ _ => keys_iff n _ _
    · exact got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => keys_iff n _ _
theorem keys_le {e} : ∀ n pw, Le (keys e n pw) (keys e (n + 1) pw)
  | 0, _ => le_none _
  | n + 1, pw => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_ite (le_refl _) (le_ite (le_refl _) (le_ite (le_bind (le_refl _) fun _ => keys_le n _) (le_bind (le_refl _) fun _ => keys_le n _)))) (le_refl _)
def show_ (n : Nat) (prompt : V) : M V := forA prompt (fun c _ => call "msvcrt.putwch" [c]) n .none
def Show_ (n : Nat) (prompt : V) (w : World) (s : S) (y : R V) : Prop := ForA prompt (fun c _ s z => z = w.ask "msvcrt.putwch" [c] s) n .none w s y
theorem show__iff {n p w s y} : Show_ n p w s y ↔ y = show_ n p w s := forA_iff fun _ _ _ _ => Iff.rfl
def keys0 (echo : V) (n : Nat) : M V := keys echo n []
def Keys0 (echo : V) (n : Nat) (w : World) (s : S) (y : R V) : Prop := Keys echo w y n [] s
theorem keys0_iff {e n w s y} : Keys0 e n w s y ↔ y = keys0 e n w s := keys_iff _ _ _
/-- For the stdin of the start: the prompt character by character, the keys, and a new line; n is the number of turns of the loops. For another stdin it is fallback_getpass, before echo_char is looked at. -/
def winGet (n : Nat) (prompt0 stream0 echo0 : O) : M V := do
  let prompt := dflt prompt0 (st "Password: ")
  let stream := dflt stream0 .none
  let echo := dflt echo0 .none
  let a ← glob "sys.stdin"
  let b ← glob "sys.__stdin__"
  if a ≠ b then call "fallback_getpass" [prompt, stream] else (do let _ ← call "_check_echo_char" [echo]; let _ ← show_ n prompt; let p ← keys0 echo n; let _ ← call "msvcrt.putwch" [.str [13]]; let _ ← call "msvcrt.putwch" [.str [10]]; return p)
def WinGetAt (n : Nat) (prompt0 stream0 echo0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prompt, Arg prompt0 (st "Password: ") prompt → ∀ stream, Arg stream0 .none stream → ∀ echo, Arg echo0 .none echo → Glob s "sys.stdin" y fun a =>
  Glob s "sys.__stdin__" y fun b =>
  (a ≠ b → y = w.ask "fallback_getpass" [prompt, stream] s) ∧ (¬(a ≠ b) → On (w.ask "_check_echo_char" [echo] s) y fun _ s =>
  Got (Show_ n prompt w s) y fun _ s =>
  Got (Keys0 echo n w s) y fun p s =>
  On (w.ask "msvcrt.putwch" [.str [13]] s) y fun _ s =>
  On (w.ask "msvcrt.putwch" [.str [10]] s) y fun _ s =>
  y = (.ok p, s))
theorem winGet_iff {n : Nat} {prompt0 stream0 echo0 : O} {w s y} : WinGetAt n prompt0 stream0 echo0 w s y ↔ y = winGet n prompt0 stream0 echo0 w s := by
  unfold WinGetAt winGet; simp only [arg_all]
  gw
theorem winGet_settled (p o e : O) : Settled fun n => winGet n p o e := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_bind (keys_le n _) fun _ => le_refl _)
/-! ### fallback_getpass (:186-194), _check_echo_char (:197-210), _raw_input (:213-239) and _readline_with_echo_char (:242-249) -/
/-- The warning, a line on the stream, and the plain reading -/
def fallback (prompt0 stream0 echo0 : O) : M V := do
  let prompt := dflt prompt0 (st "Password: ")
  let stream := dflt stream0 .none
  let echo := dflt echo0 .none
  let _ ← call "_check_echo_char" [echo]
  let _ ← call "import" [st "warnings"]
  let _ ← call "warnings.warn" [st "Can not control echo on the terminal.", cls "GetPassWarning"] [(cs "stacklevel", .int 2)]
  let o ← ifV stream (return stream) (glob' "sys.stderr")
  let _ ← call "print" [st "Warning: Password input may be echoed."] [(cs "file", o)]
  call "_raw_input" [prompt, o] [(cs "echo_char", echo)]
def FallbackAt (prompt0 stream0 echo0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prompt, Arg prompt0 (st "Password: ") prompt → ∀ stream, Arg stream0 .none stream → ∀ echo, Arg echo0 .none echo → On (w.ask "_check_echo_char" [echo] s) y fun _ s =>
  On (w.ask "import" [st "warnings"] s) y fun _ s =>
  On (w.ask "warnings.warn" [st "Can not control echo on the terminal.", cls "GetPassWarning"] s [(cs "stacklevel", .int 2)]) y fun _ s =>
  Got (fun z => IfV stream w s z (fun s => z = (.ok stream, s)) fun s => Glob' "sys.stderr" w s z) y fun o s =>
  On (w.ask "print" [st "Warning: Password input may be echoed."] s [(cs "file", o)]) y fun _ s =>
  y = w.ask "_raw_input" [prompt, o] s [(cs "echo_char", echo)]
theorem fallback_iff {prompt0 stream0 echo0 : O} {w s y} : FallbackAt prompt0 stream0 echo0 w s y ↔ y = fallback prompt0 stream0 echo0 w s := by
  unfold FallbackAt fallback; simp only [arg_all]
  gw
def noStr (n : T) : X := typeX (cs "'echo_char' must be a str or None, not " ++ n)
def noSingle (r : T) : X := builtinX "ValueError" [] (cs "'echo_char' must be a single printable ASCII character, got: " ++ r)
/-- A text of one character from the blank to the tilde is the single printable ASCII character. -/
def single (t : T) : Prop := ∃ c, t = [c] ∧ 32 ≤ c ∧ c ≤ 126
instance {t} : Decidable (single t) := match t with
  | [c] => if h : 32 ≤ c ∧ c ≤ 126 then .isTrue ⟨c, rfl, h⟩ else .isFalse fun ⟨_, e, g⟩ => h (by cases e; exact g)
  | [] => .isFalse fun ⟨_, e, _⟩ => by cases e
  | _ :: _ :: _ => .isFalse fun ⟨_, e, _⟩ => by cases e
/-- An `and` that is asked for its truth: the next step only behind a true one, and False behind a false one, whose truth is not asked again -/
def andThen (a b : M V) : M V := do let x ← a; ifV x b (return .bool false)
def AndThen (A B : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Got (A s) y fun x s => IfV x w s y (B · y) fun s => y = (.ok (.bool false), s)
theorem andThen_iff {A B : S → R V → Prop} {a b : M V} {w s y} (h1 : ∀ s z, A s z ↔ z = a w s) (h2 : ∀ s z, B s z ↔ z = b w s) : AndThen A B w s y ↔ y = andThen a b w s := by
  unfold andThen; rw [bind_run]; exact got_iff (h1 s) fun _ _ => ifV_iff (fun _ => h2 _ _) fun _ => Iff.rfl
/-- The three questions to an instance of a subclass of str, up to the first that is not true -/
def askSingle (v : V) : M V := andThen (do let n ← call "len" [v]; eqI n 1) (andThen (call "isprintable" [v]) (call "isascii" [v]))
def AskSingle (v : V) (w : World) (s : S) (y : R V) : Prop := AndThen (fun s z => On (w.ask "len" [v] s) z fun n s => EqI n 1 w s z) (AndThen (fun s z => z = w.ask "isprintable" [v] s) (fun s z => z = w.ask "isascii" [v] s) w) w s y
theorem askSingle_iff {v w s y} : AskSingle v w s y ↔ y = askSingle v w s := andThen_iff (fun _ _ => by rw [bind_run]; exact on_iff fun _ _ => eqI_iff) fun _ _ => andThen_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def nameIs (v : V) : M V := fun _ s => (.error (noStr (Im.nameOf v s)), s)
def NameIs (v : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (noStr (Im.nameOf v s)), s)
theorem nameIs_iff {v w s y} : NameIs v w s y ↔ y = nameIs v w s := Iff.rfl
/-- `if not isinstance(echo_char, str): raise ...`, and then for a text of its own or an object that is one -/
def strOnly (v : V) (a : M V) : M V := isA (isStr v) v (cls "str") a (nameIs v)
def StrOnly (v : V) (A : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := IsA (isStr v) v (cls "str") w s y (A · y) fun s => NameIs v w s y
theorem strOnly_iff {v A a w s y} (h : ∀ s z, A s z ↔ z = a w s) : StrOnly v A w s y ↔ y = strOnly v a w s := isA_iff (fun _ => h _ _) fun _ => Iff.rfl
def reprV' (v : V) : M V := do let r ← reprV v; raise (noSingle r)
def ReprV' (v : V) (w : World) (s : S) (y : R V) : Prop := ReprV w y v s fun r s => y = (.error (noSingle r), s)
theorem reprV'_iff {v w s y} : ReprV' v w s y ↔ y = reprV' v w s := by unfold ReprV' reprV'; gw
/-- None for a single printable ASCII character, else the ValueError with its repr -/
def singleOf (v : V) : M V := do
  onSome (textOf v) (fun t => if single t then return .none else reprV' v) (do let a ← askSingle v; ifV a (return .none) (reprV' v))
def SingleOf  (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => (single t → y = (.ok .none, s)) ∧ (¬(single t) → ReprV' v w s y)) (Got (AskSingle v w s) y fun a s =>
  IfV a w s y (fun s => y = (.ok .none, s)) fun s => ReprV' v w s y)
theorem singleOf_iff {v : V} {w s y} : SingleOf  v w s y ↔ y = singleOf v w s := by
  unfold SingleOf  singleOf
  gw
def checkEcho (v : V) : M V := if v = .none then return .none else strOnly v (singleOf v)
/-- None passes, what is no str is a TypeError with the name of its type, and a str has to be one character from the blank to the tilde. -/
def CheckEchoAt (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok .none, s)) ∧ (¬v = .none → StrOnly v (fun s z => SingleOf v w s z) w s y)
theorem checkEcho_iff {v w s y} : CheckEchoAt v w s y ↔ y = checkEcho v w s := by unfold CheckEchoAt checkEcho; rw [ite_run]; exact if_iff Iff.rfl (strOnly_iff fun _ _ => singleOf_iff)
/-- The prompt on the stream; what the encoding of the stream cannot write is replaced first. The answer is the prompt as it was written. -/
def sayPrompt (o : V) (t : T) : M V := do
  let p ← tryX (do let _ ← method "write" o [.str t]; return .str t) ["UnicodeEncodeError"] (fun _ => (do let e ← method ".encoding" o []; let b ← call "encode" [.str t, e, st "replace"]; let e ← method ".encoding" o []; let p ← call "decode" [b, e]; let _ ← method "write" o [p]; return p))
  let _ ← method "flush" o []
  return p
def SayPrompt  (o : V) (t : T) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (fun x' : R V => Got (Method "write" o [.str t] [] w s) x' fun _ s =>
  x' = (.ok (.str t), s)) ["UnicodeEncodeError"] z (fun _ s => Got (Method ".encoding" o [] [] w s) z fun e s =>
  On (w.ask "encode" [.str t, e, st "replace"] s) z fun b s =>
  Got (Method ".encoding" o [] [] w s) z fun e s =>
  On (w.ask "decode" [b, e] s) z fun p s =>
  Got (Method "write" o [p] [] w s) z fun _ s =>
  z = (.ok p, s)) fun v s => z = (.ok v, s)) y fun p s =>
  Got (Method "flush" o [] [] w s) y fun _ s =>
  y = (.ok p, s)
theorem sayPrompt_iff {o : V} {t : T} {w s y} : SayPrompt  o t w s y ↔ y = sayPrompt o t w s := by
  unfold SayPrompt  sayPrompt
  gw
/-- `line[-1]` -/
def lastOf (l : V) : M V := onSome (textOf l) (fun t => onSome t.getLast? (fun c => return .str [c]) (raise badShape)) (onSome (rawOf l) (fun t => onSome t.getLast? (fun c => return .int c) (raise badShape)) (if (pairsOf l).isSome = true then raise (builtinX "KeyError" ["LookupError"] (cs "-1")) else itemOf l (.int (-1))))
def LastOf (l : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf l) (fun t => (∀ (a : T) (c : Nat), t = a ++ [c] → y = (.ok (.str [c]), s)) ∧ (t = [] → y = (.error badShape, s))) (OnSome (rawOf l) (fun t => (∀ (a : T) (c : Nat), t = a ++ [c] → y = (.ok (.int c), s)) ∧ (t = [] → y = (.error badShape, s)))
  (((pairsOf l).isSome = true → y = (.error (builtinX "KeyError" ["LookupError"] (cs "-1")), s)) ∧ (¬(pairsOf l).isSome = true → ItemOfAt l (.int (-1)) w s y)))
theorem last_iff {f : Nat → V} {t : T} {w s} {y : R V} : ((∀ (a : T) (c : Nat), t = a ++ [c] → y = (.ok (f c), s)) ∧ (t = [] → y = (.error badShape, s))) ↔ y = (onSome t.getLast? (fun c => return f c) (raise badShape) : M V) w s := by
  rcases List.eq_nil_or_concat t with rfl | ⟨a, c, rfl⟩
  · exact ⟨fun q => q.2 rfl, fun q => ⟨fun a c e => (by simp at e), fun _ => q⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat]
    exact ⟨fun q => q.1 a c rfl, fun q => ⟨fun a' c' e => (by obtain ⟨_, h2⟩ := List.append_inj' e rfl; cases h2; exact q), fun e => by simp at e⟩⟩
theorem lastOf_iff {l w s y} : LastOf l w s y ↔ y = lastOf l w s := onSome_iff (fun _ => last_iff (f := fun c => .str [c])) (onSome_iff (fun _ => last_iff (f := fun c => .int c)) (by rw [ite_run]; exact if_iff Iff.rfl itemOf_iff))
/-- The line without one newline at its end; an empty one is EOFError. -/
def chomp (l : V) : M V := do
  ifV l (do let c ← lastOf l; let e ← eqT c "\n"; ifV e (sliceD l "[:-1]" "slice(None, -1, None)" List.dropLast) (return l)) (raise eofX)
def Chomp  (l : V) (w : World) (s : S) (y : R V) : Prop := IfV l w s y (fun s => Got (LastOf l w s) y fun c s =>
  Got (EqT c "\n" w s) y fun e s =>
  IfV e w s y (fun s => SliceD l "[:-1]" "slice(None, -1, None)" List.dropLast w s y) fun s => y = (.ok l, s)) fun s => y = (.error eofX, s)
theorem chomp_iff {l : V} {w s y} : Chomp  l w s y ↔ y = chomp l w s := by
  unfold Chomp  chomp
  gw
/-- The prompt is written, and a line is read, by the editor when there is an echo character -/
def rawInput (prompt0 stream0 input0 echo0 ctrl0 : O) : M V := do
  let prompt := dflt prompt0 (st "")
  let stream := dflt stream0 .none
  let input := dflt input0 .none
  let echo := dflt echo0 .none
  let ctrl := dflt ctrl0 .none
  let o ← ifV stream (return stream) (glob' "sys.stderr")
  let i ← ifV input (return input) (glob' "sys.stdin")
  let t ← strN prompt
  let p ← (if t = [] then return st "" else sayPrompt o t)
  ifV echo (call "_readline_with_echo_char" [o, i, echo, ctrl, p]) (do let l ← method "readline" i []; chomp l)
def RawInputAt (prompt0 stream0 input0 echo0 ctrl0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prompt, Arg prompt0 (st "") prompt → ∀ stream, Arg stream0 .none stream → ∀ input, Arg input0 .none input → ∀ echo, Arg echo0 .none echo → ∀ ctrl, Arg ctrl0 .none ctrl → Got (fun z => IfV stream w s z (fun s => z = (.ok stream, s)) fun s => Glob' "sys.stderr" w s z) y fun o s =>
  Got (fun z => IfV input w s z (fun s => z = (.ok input, s)) fun s => Glob' "sys.stdin" w s z) y fun i s =>
  StrN prompt w s y fun t s =>
  Got (fun z => (t = [] → z = (.ok (st ""), s)) ∧ (¬(t = []) → SayPrompt o t w s z)) y fun p s =>
  IfV echo w s y (fun s => y = w.ask "_readline_with_echo_char" [o, i, echo, ctrl, p] s) fun s => Got (Method "readline" i [] [] w s) y fun l s =>
  Chomp l w s y
theorem rawInput_iff {prompt0 stream0 input0 echo0 ctrl0 : O} {w s y} : RawInputAt prompt0 stream0 input0 echo0 ctrl0 w s y ↔ y = rawInput prompt0 stream0 input0 echo0 ctrl0 w s := by
  unfold RawInputAt rawInput; simp only [arg_all]
  gw
/-- A new editor with the characters of the terminal, or else the usual ones, reads the line. -/
def echoLine (stream input echo : V) (ctrl0 prompt0 : O) : M V := do
  let ctrl := dflt ctrl0 .none
  let prompt := dflt prompt0 (st "")
  let c ← (if ctrl = .none then return dictV posixKeys else return ctrl)
  let e ← call "_PasswordLineEditor" [stream, echo, c, prompt]
  method "readline" e [input]
def EchoLineAt (stream input echo : V) (ctrl0 prompt0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ ctrl, Arg ctrl0 .none ctrl → ∀ prompt, Arg prompt0 (st "") prompt → Got (fun z => (ctrl = .none → z = (.ok (dictV posixKeys), s)) ∧ (¬(ctrl = .none) → z = (.ok ctrl, s))) y fun c s =>
  On (w.ask "_PasswordLineEditor" [stream, echo, c, prompt] s) y fun e s =>
  Method "readline" e [input] [] w s y
theorem echoLine_iff {stream input echo : V} {ctrl0 prompt0 : O} {w s y} : EchoLineAt stream input echo ctrl0 prompt0 w s y ↔ y = echoLine stream input echo ctrl0 prompt0 w s := by
  unfold EchoLineAt echoLine; simp only [arg_all]
  gw

/-! ### _PasswordLineEditor (:252-409)
password and dispatch are objects of their own, known by a number (Sx/Xml.lean): the state has what they hold. -/
/-- `d[k]` for a text k of the source: of a dict its value or a KeyError; a list, a tuple, a text, bytes and a bytearray take no text as an index, and None, a number and a float have no members; an object is asked. -/
def under (d : V) (k : String) : M V := Sc.itemAt d (st k)
def Under (d : V) (k : String) (w : World) (s : S) (y : R V) : Prop := Sc.ItemAt d (st k) w s y
theorem under_iff {d k w s y} : Under d k w s y ↔ y = under d k w s := Sc.itemAt_iff
/-- The keys of dispatch in the order of the source, with the methods for them -/
def table : List (String × String) := [("SOH", "handle_move_start"), ("ENQ", "handle_move_end"), ("VT", "handle_kill_forward"), ("KILL", "handle_kill_line"), ("WERASE", "handle_erase_word"), ("ERASE", "handle_erase"), ("BS", "handle_erase"), ("LNEXT", "handle_literal_next"), ("EOF", "handle_eof"), ("INTR", "handle_interrupt")]
def bound (n : String) : V := .meth (cs ("self." ++ n))
def looked (d : V) : List (String × String) → List (V × V) → M (List (V × V)) | [], a => return a | p :: l, a => do let k ← under d p.1; looked d l (a ++ [(k, bound p.2)])
def Looked (d : V) (w : World) (y : R (List (V × V))) : List (String × String) → List (V × V) → S → Prop | [], a, s => y = (.ok a, s) | p :: l, a, s => Got (Under d p.1 w s) y fun k s => Looked d w y l (a ++ [(k, bound p.2)]) s
theorem looked_iff {d w y} : ∀ l a s, Looked d w y l a s ↔ y = looked d l a w s
  | [], _, _ => Iff.rfl
  | _ :: l, _, _ => by unfold Looked looked; rw [bind_run]; exact got_iff (fun _ => under_iff) fun _ _ => looked_iff l _ _
/-- A new dict of pairs, put in one after another: of two equal keys the first stays, with the later value. -/
def build : List (V × V) → List (V × V) → M (List (V × V)) | [], a => return a | p :: l, a => do let _ ← hashK p.1; fun w s => build l (storeBy (sameKey s p.1) p.1 p.2 a) w s
def Build (w : World) (y : R (List (V × V))) : List (V × V) → List (V × V) → S → Prop | [], a, s => y = (.ok a, s) | p :: l, a, s => Got (HashK p.1 w s) y fun _ s => ∀ r, StoreBy (SameKey s p.1) a p.1 p.2 r → Build w y l r s
theorem build_iff {w y} : ∀ l a s, Build w y l a s ↔ y = build l a w s
  | [], _, _ => Iff.rfl
  | p :: l, a, s => by unfold Build build; rw [bind_run]; exact got_iff (fun _ => hashK_iff) fun _ s => by rw [all_storeBy]; exact build_iff l _ s
def dispatchOf (d : V) : M (List (V × V)) := do let l ← looked d table []; build (l ++ [(.str [0], bound "handle_nop")]) []
def DispatchOf (d : V) (w : World) (s : S) (y : R (List (V × V))) : Prop := Got (fun z => Looked d w z [("SOH", "handle_move_start"), ("ENQ", "handle_move_end"), ("VT", "handle_kill_forward"), ("KILL", "handle_kill_line"), ("WERASE", "handle_erase_word"), ("ERASE", "handle_erase"), ("BS", "handle_erase"), ("LNEXT", "handle_literal_next"), ("EOF", "handle_eof"), ("INTR", "handle_interrupt")] [] s) y
  fun l s => Build w y (l ++ [(.str [0], bound "handle_nop")]) [] s
theorem dispatchOf_iff {d w s y} : DispatchOf d w s y ↔ y = dispatchOf d w s := by unfold dispatchOf; rw [bind_run]; exact got_iff (fun _ => looked_iff _ _ _) fun _ _ => build_iff _ _ _
def edInit (stream echo ctrl : V) (prompt0 : O) : M V := do
  let _ ← keep [("self.stream", stream), ("self.echo_char", echo), ("self.prompt", dflt prompt0 (st ""))]
  let p ← fresh .nil
  let _ ← keep [("self.password", p), ("self.cursor_pos", .int 0), ("self.eof_pressed", .bool false), ("self.literal_next", .bool false), ("self.ctrl", ctrl)]
  let l ← dispatchOf ctrl
  let d ← fresh (dictV l)
  keep [("self.dispatch", d)]
/-- The attributes in the order of the body: the password is a new empty list, and dispatch a new dict from the characters of ctrl_chars to the methods of self. An error in ctrl_chars leaves the others set. -/
def EdInitAt (stream echo ctrl : V) (prompt0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prompt, Arg prompt0 (st "") prompt → Fresh .nil (told [("self.stream", stream), ("self.echo_char", echo), ("self.prompt", prompt)] s) y fun p s =>
  Got (DispatchOf ctrl w (told [("self.password", p), ("self.cursor_pos", .int 0), ("self.eof_pressed", .bool false), ("self.literal_next", .bool false), ("self.ctrl", ctrl)] s)) y fun l s => Fresh (dictV l) s y fun d s => y = (.ok .none, told [("self.dispatch", d)] s)
theorem edInit_iff {a b c p w s y} : EdInitAt a b c p w s y ↔ y = edInit a b c p w s := by
  unfold EdInitAt edInit; simp only [arg_all, bind_run, keep_run, then_ok]
  exact fresh_iff fun _ _ => got_iff (fun _ => dispatchOf_iff) fun _ _ => fresh_iff fun _ _ => Iff.rfl
/-- `c * n` -/
def times (t : T) (n : Int) : T := (List.replicate n.toNat t).flatten
/-- self.password and its members -/
def passList : M (V × List V) := do
  let r ← ownA "self.password" "_PasswordLineEditor"
  let l ← heldAs listOf r
  return (r, l)
def PassList   (w : World) (s : S) (y : R (V × List V)) : Prop := Own s "self.password" "_PasswordLineEditor" y fun r =>
  HeldAs listOf r s y fun l =>
  y = (.ok (r, l), s)
theorem passList_iff  {w s y} : PassList   w s y ↔ y = passList  w s := by
  unfold PassList  passList
  gw
/-- self.cursor_pos -/
def cursor : M (Int) := do
  let c ← ownA "self.cursor_pos" "_PasswordLineEditor"
  onSome (numOf c) (fun i => return i) (raise badShape)
def Cursor   (w : World) (s : S) (y : R (Int)) : Prop := Own s "self.cursor_pos" "_PasswordLineEditor" y fun c =>
  OnSome (numOf c) (fun i => y = (.ok i, s)) (y = (.error badShape, s))
theorem cursor_iff  {w s y} : Cursor   w s y ↔ y = cursor  w s := by
  unfold Cursor  cursor
  gw
/-- `o.write(self.prompt + self.echo_char * len(self.password))` -/
def onLine (o : V) : M V := do
  if known o = true then raise (attrX o "write") else (do let p ← ownA "self.prompt" "_PasswordLineEditor"; let e ← ownA "self.echo_char" "_PasswordLineEditor"; let r ← passList; onSome (textOf p) (fun pt => onSome (textOf e) (fun et => call "write" [o, .str (pt ++ times et r.2.length)]) (raise badShape)) (raise badShape))
def OnLine  (o : V) (w : World) (s : S) (y : R V) : Prop := (known o = true → y = (.error (attrX o "write"), s)) ∧ (¬(known o = true) → Own s "self.prompt" "_PasswordLineEditor" y fun p =>
  Own s "self.echo_char" "_PasswordLineEditor" y fun e =>
  Got (PassList w s) y fun r s =>
  OnSome (textOf p) (fun pt => OnSome (textOf e) (fun et => y = w.ask "write" [o, .str (pt ++ times et r.2.length)] s) (y = (.error badShape, s))) (y = (.error badShape, s)))
theorem onLine_iff {o : V} {w s y} : OnLine  o w s y ↔ y = onLine o w s := by
  unfold OnLine  onLine
  gw
/-- `prompt_len + clear_len` for a prev_len that is no number, or `' ' * (...)` for a float -/
def noNum (v : V) : X := if (Dt.Ut.fltOf v).isSome = true then typeX (cs "can't multiply sequence by non-int of type 'float'") else typeX (cs "unsupported operand type(s) for +: 'int' and '" ++ (kindOf v ++ cs "'"))
/-- The write of the stream is looked up before its argument is made. -/
def noBlank (v : V) : M V := do let o ← ownA "self.stream" "_PasswordLineEditor"; if known o = true then raise (attrX o "write") else if known v = true then raise (noNum v) else raise badShape
def NoBlank (v : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.stream" "_PasswordLineEditor" y fun o => (known o = true → y = (.error (attrX o "write"), s)) ∧ (¬known o = true → (known v = true → y = (.error (noNum v), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem noBlank_iff {v w s y} : NoBlank v w s y ↔ y = noBlank v w s := by
  unfold noBlank; rw [bind_run]; exact own_iff fun _ => by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
/-- What a text says to a number of times that is no Py_ssize_t (sequence_repeat, Objects/abstract.c:1157-1174) -/
def farTimes : X := builtinX "OverflowError" ["ArithmeticError"] (cs "cannot fit 'int' into an index-sized integer")
/-- `o.write('\r' + ' ' * n + '\r')`: write is looked up first. -/
def wipe (o : V) (n : Int) : M V := if known o = true then raise (attrX o "write") else if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then call "write" [o, .str (13 :: (times [32] n ++ [13]))] else raise farTimes
def Wipe (o : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (known o = true → y = (.error (attrX o "write"), s)) ∧ (¬known o = true → (-2 ^ 63 ≤ n ∧ n < 2 ^ 63 → ∀ t : T, (t.length = n.toNat ∧ ∀ d ∈ t, d = 32) → y = w.ask "write" [o, .str (13 :: (t ++ [13]))] s) ∧ (¬(-2 ^ 63 ≤ n ∧ n < 2 ^ 63) → y = (.error farTimes, s)))
theorem wipe_iff {o n w s y} : Wipe o n w s y ↔ y = wipe o n w s := by
  have e : times [32] n = List.replicate n.toNat 32 := by
    unfold times; induction n.toNat with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl
  unfold wipe Wipe; rw [ite_run, ite_run, e]
  refine if_iff Iff.rfl (if_iff ⟨fun q => q _ ⟨List.length_replicate, fun _ m => List.eq_of_mem_replicate m⟩, fun q t h => ?_⟩ Iff.rfl)
  rw [List.eq_replicate_iff.2 h]; exact q
/-- The line is made blank over the prompt and prev_len characters, or as many as the password has now, and written anew with one echo character for each of the password; then the cursor goes back to its place. -/
def refresh (prev0 : O) : M V := do
  let prev := dflt prev0 .none
  let p ← ownA "self.prompt" "_PasswordLineEditor"
  onSome (textOf p) (fun pt => (do let clear ← (if prev = .none then (do let r ← passList; return .int r.2.length) else return prev); onSome (numOf clear) (fun c => (do let o ← ownA "self.stream" "_PasswordLineEditor"; let _ ← wipe o (pt.length + c); let o ← ownA "self.stream" "_PasswordLineEditor"; let _ ← onLine o; let i ← cursor; let r ← passList; let _ ← (if i < r.2.length then (do let o ← ownA "self.stream" "_PasswordLineEditor"; method "write" o [.str (times [8] (r.2.length - i))]) else return .none); let o ← ownA "self.stream" "_PasswordLineEditor"; let _ ← method "flush" o []; return .none)) (noBlank clear))) (raise badShape)
def RefreshAt (prev0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ prev, Arg prev0 .none prev → Own s "self.prompt" "_PasswordLineEditor" y fun p =>
  OnSome (textOf p) (fun pt => Got (fun z => (prev = .none → Got (PassList w s) z fun r s =>
  z = (.ok (.int r.2.length), s)) ∧ (¬(prev = .none) → z = (.ok prev, s))) y fun clear s =>
  OnSome (numOf clear) (fun c => Own s "self.stream" "_PasswordLineEditor" y fun o =>
  Got (Wipe o (pt.length + c) w s) y fun _ s =>
  Own s "self.stream" "_PasswordLineEditor" y fun o =>
  Got (OnLine o w s) y fun _ s =>
  Got (Cursor w s) y fun i s =>
  Got (PassList w s) y fun r s =>
  Got (fun z => (i < r.2.length → Own s "self.stream" "_PasswordLineEditor" z fun o =>
  Method "write" o [.str (times [8] (r.2.length - i))] [] w s z) ∧ (¬(i < r.2.length) → z = (.ok .none, s))) y fun _ s =>
  Own s "self.stream" "_PasswordLineEditor" y fun o =>
  Got (Method "flush" o [] [] w s) y fun _ s =>
  y = (.ok .none, s)) (NoBlank clear w s y)) (y = (.error badShape, s))
theorem refresh_iff {prev0 : O} {w s y} : RefreshAt prev0 w s y ↔ y = refresh prev0 w s := by
  unfold RefreshAt refresh; simp only [arg_all]
  repeat' first | exact wipe_iff | gw1
/-- `l.insert(i, x)` and the places of a slice: a negative i counts from the end, and one beyond the ends is the end. -/
def spotIn (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n
def SpotIn (n : Nat) (i : Int) (k : Nat) : Prop := (0 ≤ i → i ≤ n → i = k) ∧ (n < i → k = n) ∧ (i < 0 → 0 ≤ i + n → i + n = k) ∧ (i + n < 0 → k = 0)
theorem spotIn_iff {n i k} : SpotIn n i k ↔ k = spotIn n i := by
  unfold SpotIn spotIn; split <;> constructor
  · intro h; by_cases g : 0 ≤ i + n
    · have := h.2.2.1 ‹_› g; omega
    · have := h.2.2.2 (by omega); omega
  · intro h; omega
  · intro h; by_cases g : i ≤ n
    · have := h.1 (by omega) g; omega
    · have := h.2.1 (by omega); omega
  · intro h; omega
/-- The list r holds l now. -/
def hold (r : V) (l : List V) : M V := fun w s => writeTo r (V.list l) w s
def Hold (r : V) (l : List V) (_ : World) (s : S) (y : R V) : Prop := WriteTo r (V.list l) s y
theorem hold_iff {r l w s y} : Hold r l w s y ↔ y = hold r l w s := writeTo_iff
def putIn (r : V) (l : List V) (i : Int) (x : V) : M V := hold r (l.take (spotIn l.length i) ++ x :: l.drop (spotIn l.length i))
def PutIn (r : V) (l : List V) (i : Int) (x : V) (w : World) (s : S) (y : R V) : Prop := ∀ k, SpotIn l.length i k → Hold r (l.take k ++ x :: l.drop k) w s y
theorem putIn_iff {r l i x w s y} : PutIn r l i x w s y ↔ y = putIn r l i x w s := by unfold PutIn; simp only [spotIn_iff, forall_eq]; exact hold_iff
/-- `del l[i:j]`; without j to the end -/
def cutOut (r : V) (l : List V) (i j : Int) : M V := hold r (l.take (spotIn l.length i) ++ l.drop (max (spotIn l.length i) (spotIn l.length j)))
def CutOut (r : V) (l : List V) (i j : Int) (w : World) (s : S) (y : R V) : Prop := ∀ a, SpotIn l.length i a → ∀ b, SpotIn l.length j b → (a ≤ b → Hold r (l.take a ++ l.drop b) w s y) ∧ (b < a → Hold r l w s y)
theorem cutOut_iff {r l i j w s y} : CutOut r l i j w s y ↔ y = cutOut r l i j w s := by
  unfold CutOut cutOut; simp only [spotIn_iff, forall_eq, hold_iff]
  by_cases h : spotIn l.length i ≤ spotIn l.length j
  · rw [Nat.max_eq_right h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h (by omega)⟩⟩
  · rw [Nat.max_eq_left (by omega), List.take_append_drop]; exact ⟨fun q => q.2 (by omega), fun q => ⟨fun n => absurd n h, fun _ => q⟩⟩
/-- `del l[i]` -/
def delX : X := builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")
def dropOne (r : V) (l : List V) (i : Int) : M V := if -(l.length : Int) ≤ i ∧ i < l.length then hold r (l.eraseIdx (spotIn l.length i)) else raise delX
def DropOne (r : V) (l : List V) (i : Int) (w : World) (s : S) (y : R V) : Prop := (-(l.length : Int) ≤ i ∧ i < l.length → ∀ k, SpotIn l.length i k → ∀ a x b, l = a ++ x :: b → a.length = k → Hold r (a ++ b) w s y) ∧ (¬(-(l.length : Int) ≤ i ∧ i < l.length) → y = (.error delX, s))
theorem dropOne_iff {r l i w s y} : DropOne r l i w s y ↔ y = dropOne r l i w s := by
  unfold DropOne dropOne; rw [ite_run]
  refine if_iff2 (fun h => ?_) fun _ => Iff.rfl
  simp only [spotIn_iff, forall_eq]
  have lt : spotIn l.length i < l.length := by unfold spotIn; split <;> omega
  constructor
  · intro q
    have e : l = l.take (spotIn l.length i) ++ l[spotIn l.length i] :: l.drop (spotIn l.length i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
    rw [List.eraseIdx_eq_take_drop_succ]; exact hold_iff.1 (q _ _ _ e (by rw [List.length_take]; omega))
  · intro q a x b e n
    have : l.eraseIdx (spotIn l.length i) = a ++ b := by rw [← n]; subst e; simp [List.eraseIdx_append_of_length_le]
    rw [this] at q; exact hold_iff.2 q
/-- `o.write(self.echo_char)` -/
def sendEcho (o : V) : M V := do
  if known o = true then raise (attrX o "write") else (do let e ← ownA "self.echo_char" "_PasswordLineEditor"; call "write" [o, e])
def SendEcho  (o : V) (w : World) (s : S) (y : R V) : Prop := (known o = true → y = (.error (attrX o "write"), s)) ∧ (¬(known o = true) → Own s "self.echo_char" "_PasswordLineEditor" y fun e =>
  y = w.ask "write" [o, e] s)
theorem sendEcho_iff {o : V} {w s y} : SendEcho  o w s y ↔ y = sendEcho o w s := by
  unfold SendEcho  sendEcho
  gw
/-- The character goes to the place of the cursor, which moves on by one; at the end only an echo character is written, and elsewhere the whole line anew. -/
def insertChar (c : V) : M V := do
  let r ← passList
  let i ← cursor
  let _ ← putIn r.1 r.2 i c
  let i ← cursor
  let _ ← keep [("self.cursor_pos", .int (i + 1))]
  let i ← cursor
  let r ← passList
  if i < r.2.length then (do let _ ← call "self.refresh_display" []; return .none) else (do let o ← ownA "self.stream" "_PasswordLineEditor"; let _ ← sendEcho o; let o ← ownA "self.stream" "_PasswordLineEditor"; let _ ← method "flush" o []; return .none)
def InsertCharAt (c : V) (w : World) (s : S) (y : R V) : Prop := Got (PassList w s) y fun r s =>
  Got (Cursor w s) y fun i s =>
  Got (PutIn r.1 r.2 i c w s) y fun _ s =>
  Got (Cursor w s) y fun i s =>
  Got (fun z : R V => z = (.ok .none, told [("self.cursor_pos", .int (i + 1))] s)) y fun _ s =>
  Got (Cursor w s) y fun i s =>
  Got (PassList w s) y fun r s =>
  (i < r.2.length → On (w.ask "self.refresh_display" [] s) y fun _ s =>
  y = (.ok .none, s)) ∧ (¬(i < r.2.length) → Own s "self.stream" "_PasswordLineEditor" y fun o =>
  Got (SendEcho o w s) y fun _ s =>
  Own s "self.stream" "_PasswordLineEditor" y fun o =>
  Got (Method "flush" o [] [] w s) y fun _ s =>
  y = (.ok .none, s))
theorem insertChar_iff {c : V} {w s y} : InsertCharAt c w s y ↔ y = insertChar c w s := by
  unfold InsertCharAt insertChar
  gw
def isEol (c : V) : M V := Xs.inM c (Dt.tupleV [.str [13], .str [10]])
/-- `char in ('\r', '\n')` -/
def IsEolAt (c : V) (w : World) (s : S) (y : R V) : Prop := Xs.InAt c (Dt.tupleV [.str [13], .str [10]]) w s y
theorem isEol_iff {c w s y} : IsEolAt c w s y ↔ y = isEol c w s := Xs.in_iff
/-- `char == self.ctrl['EOF']` -/
def isEof (c : V) : M V := do
  let d ← ownA "self.ctrl" "_PasswordLineEditor"
  let e ← under d "EOF"
  eqV c e
def IsEofAt (c : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.ctrl" "_PasswordLineEditor" y fun d =>
  Got (Under d "EOF" w s) y fun e s =>
  EqV c e w s y
theorem isEof_iff {c : V} {w s y} : IsEofAt c w s y ↔ y = isEof c w s := by
  unfold IsEofAt isEof
  gw
/-- The cursor goes to the beginning. -/
def moveStart : M V := do
  let _ ← keep [("self.cursor_pos", .int 0)]
  let _ ← call "self.refresh_display" []
  return .none
def MoveStartAt  (w : World) (s : S) (y : R V) : Prop := Got (fun z : R V => z = (.ok .none, told [("self.cursor_pos", .int 0)] s)) y fun _ s =>
  On (w.ask "self.refresh_display" [] s) y fun _ s =>
  y = (.ok .none, s)
theorem moveStart_iff  {w s y} : MoveStartAt  w s y ↔ y = moveStart  w s := by
  unfold MoveStartAt moveStart
  gw
/-- The cursor goes behind the last character. -/
def moveEnd : M V := do
  let r ← passList
  let _ ← keep [("self.cursor_pos", .int r.2.length)]
  let _ ← call "self.refresh_display" []
  return .none
def MoveEndAt  (w : World) (s : S) (y : R V) : Prop := Got (PassList w s) y fun r s =>
  Got (fun z : R V => z = (.ok .none, told [("self.cursor_pos", .int r.2.length)] s)) y fun _ s =>
  On (w.ask "self.refresh_display" [] s) y fun _ s =>
  y = (.ok .none, s)
theorem moveEnd_iff  {w s y} : MoveEndAt  w s y ↔ y = moveEnd  w s := by
  unfold MoveEndAt moveEnd
  gw
/-- The character before the cursor goes; at the beginning nothing is done or written. -/
def erase : M V := do
  let i ← cursor
  if i = 0 then return .none else if i < 0 then raise assertX else (do let _ ← keep [("self.cursor_pos", .int (i - 1))]; let r ← passList; let j ← cursor; let _ ← dropOne r.1 r.2 j; let _ ← call "self.refresh_display" [.int r.2.length]; return .none)
def EraseAt  (w : World) (s : S) (y : R V) : Prop := Got (Cursor w s) y fun i s =>
  (i = 0 → y = (.ok .none, s)) ∧ (¬(i = 0) → (i < 0 → y = (.error assertX, s)) ∧ (¬(i < 0) → Got (fun z : R V => z = (.ok .none, told [("self.cursor_pos", .int (i - 1))] s)) y fun _ s =>
  Got (PassList w s) y fun r s =>
  Got (Cursor w s) y fun j s =>
  Got (DropOne r.1 r.2 j w s) y fun _ s =>
  On (w.ask "self.refresh_display" [.int r.2.length] s) y fun _ s =>
  y = (.ok .none, s)))
theorem erase_iff  {w s y} : EraseAt  w s y ↔ y = erase  w s := by
  unfold EraseAt erase
  gw
/-- All goes: the list itself is emptied. -/
def killLine : M V := do
  let r ← passList
  let _ ← hold r.1 []
  let _ ← keep [("self.cursor_pos", .int 0)]
  let _ ← call "self.refresh_display" [.int r.2.length]
  return .none
def KillLineAt  (w : World) (s : S) (y : R V) : Prop := Got (PassList w s) y fun r s =>
  Got (Hold r.1 [] w s) y fun _ s =>
  Got (fun z : R V => z = (.ok .none, told [("self.cursor_pos", .int 0)] s)) y fun _ s =>
  On (w.ask "self.refresh_display" [.int r.2.length] s) y fun _ s =>
  y = (.ok .none, s)
theorem killLine_iff  {w s y} : KillLineAt  w s y ↔ y = killLine  w s := by
  unfold KillLineAt killLine
  gw
/-- What stands from the cursor on goes, and the cursor stays. -/
def killForward : M V := do
  let r ← passList
  let i ← cursor
  let _ ← cutOut r.1 r.2 i r.2.length
  let _ ← call "self.refresh_display" [.int r.2.length]
  return .none
def KillForwardAt  (w : World) (s : S) (y : R V) : Prop := Got (PassList w s) y fun r s =>
  Got (Cursor w s) y fun i s =>
  Got (CutOut r.1 r.2 i r.2.length w s) y fun _ s =>
  On (w.ask "self.refresh_display" [.int r.2.length] s) y fun _ s =>
  y = (.ok .none, s)
theorem killForward_iff  {w s y} : KillForwardAt  w s y ↔ y = killForward  w s := by
  unfold KillForwardAt killForward
  gw
/-- `while self.cursor_pos > 0 and self.password[self.cursor_pos - 1] == ' ': self.cursor_pos -= 1`, and with yes = false the same with `!=` -/
def back (yes : Bool) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let i ← cursor
    if i ≤ 0 then return .none else do
      let r ← passList
      let c ← itemOf (V.list r.2) (.int (i - 1))
      let b ← (if yes = true then eqT c " " else neT c " ")
      ifV b (do let i ← cursor; let _ ← keep [("self.cursor_pos", .int (i - 1))]; back yes n) (return .none)
def Back (yes : Bool) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (Cursor w s) y fun i s => (i ≤ 0 → y = (.ok .none, s)) ∧ (¬i ≤ 0 → Got (PassList w s) y fun r s => Got (ItemOfAt (V.list r.2) (.int (i - 1)) w s) y fun c s => Got (fun z => (yes = true → EqT c " " w s z) ∧ (¬yes = true → NeT c " " w s z)) y fun b s =>
      IfV b w s y (fun s => Got (Cursor w s) y fun i s => Back yes w y n (told [("self.cursor_pos", .int (i - 1))] s)) fun s => y = (.ok .none, s))
theorem back_iff {b w y} : ∀ n s, Back b w y n s ↔ y = back b n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold Back back; rw [bind_run]
    refine got_iff (fun _ => cursor_iff) fun _ _ => ?_
    simp only [ite_run, bind_run]
    refine if_iff Iff.rfl (got_iff (fun _ => passList_iff) fun _ _ => got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => if_iff eqT_iff neT_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl)
    simp only [bind_run, keep_run, then_ok]
    exact got_iff (fun _ => cursor_iff) fun _ _ => back_iff n _
theorem back_le {b} : ∀ n, Le (back b n) (back b (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => back_le n) (le_refl _))
def blanks (n : Nat) : M V := back true n
def Blanks (n : Nat) (w : World) (s : S) (y : R V) : Prop := Back true w y n s
theorem blanks_iff {n w s y} : Blanks n w s y ↔ y = blanks n w s := back_iff _ _
def letters (n : Nat) : M V := back false n
def Letters (n : Nat) (w : World) (s : S) (y : R V) : Prop := Back false w y n s
theorem letters_iff {n w s y} : Letters n w s y ↔ y = letters n w s := back_iff _ _
/-- Back over the blanks and then over the characters that are none: what is between goes. n is the number of turns of the two loops. -/
def eraseWord (n : Nat) : M V := do
  let old ← cursor
  let _ ← blanks n
  let _ ← letters n
  let r ← passList
  let i ← cursor
  let _ ← cutOut r.1 r.2 i old
  let _ ← call "self.refresh_display" [.int r.2.length]
  return .none
def EraseWordAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := Got (Cursor w s) y fun old s =>
  Got (Blanks n w s) y fun _ s =>
  Got (Letters n w s) y fun _ s =>
  Got (PassList w s) y fun r s =>
  Got (Cursor w s) y fun i s =>
  Got (CutOut r.1 r.2 i old w s) y fun _ s =>
  On (w.ask "self.refresh_display" [.int r.2.length] s) y fun _ s =>
  y = (.ok .none, s)
theorem eraseWord_iff {n : Nat} {w s y} : EraseWordAt n w s y ↔ y = eraseWord n w s := by
  unfold EraseWordAt eraseWord
  gw
theorem eraseWord_settled : Settled eraseWord := settled fun n => le_bind (le_refl _) fun _ => le_bind (back_le n) fun _ => le_bind (back_le n) fun _ => le_refl _
/-- The next character stands for itself. The state has to be the object False. -/
def literalNext : M V := do
  let b ← ownA "self.literal_next" "_PasswordLineEditor"
  if b = .bool false then keep [("self.literal_next", .bool true)] else raise assertX
def LiteralNextAt  (w : World) (s : S) (y : R V) : Prop := Own s "self.literal_next" "_PasswordLineEditor" y fun b =>
  (b = .bool false → y = (.ok .none, told [("self.literal_next", .bool true)] s)) ∧ (¬(b = .bool false) → y = (.error assertX, s))
theorem literalNext_iff  {w s y} : LiteralNextAt  w s y ↔ y = literalNext  w s := by
  unfold LiteralNextAt literalNext
  gw
/-- The same for the end of the file -/
def pressEof : M V := do
  let b ← ownA "self.eof_pressed" "_PasswordLineEditor"
  if b = .bool false then keep [("self.eof_pressed", .bool true)] else raise assertX
def PressEofAt  (w : World) (s : S) (y : R V) : Prop := Own s "self.eof_pressed" "_PasswordLineEditor" y fun b =>
  (b = .bool false → y = (.ok .none, told [("self.eof_pressed", .bool true)] s)) ∧ (¬(b = .bool false) → y = (.error assertX, s))
theorem pressEof_iff  {w s y} : PressEofAt  w s y ↔ y = pressEof  w s := by
  unfold PressEofAt pressEof
  gw
/-- handle_interrupt and handle_nop: nothing is looked at. -/
def halt : M V := raise interrupt
def HaltAt (_ : World) (s : S) (y : R V) : Prop := y = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s)
theorem halt_iff {w s y} : HaltAt w s y ↔ y = halt w s := Iff.rfl
def nop : M V := return .none
def NopAt (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem nop_iff {w s y} : NopAt w s y ↔ y = nop w s := Iff.rfl
/-- `self.dispatch.get(char)` -/
def handler (c : V) : M V := do
  let d ← ownA "self.dispatch" "_PasswordLineEditor"
  let _ ← hashK c
  let l ← heldAs pairsOf d
  fun _ s => (.ok ((findBy (sameKey s c) l).getD .none), s)
def Handler (c : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.dispatch" "_PasswordLineEditor" y fun d => Got (HashK c w s) y fun _ s => HeldAs pairsOf d s y fun l => FindBy (SameKey s c) l (fun v => y = (.ok v, s)) (y = (.ok .none, s))
theorem handler_iff {c w s y} : Handler c w s y ↔ y = handler c w s := by
  unfold handler; simp only [bind_run]
  refine own_iff fun _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun l => (findBy_iff sameKey_iff (p := fun v => (.ok v, s)) (q := (.ok .none, s)) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findBy (sameKey s c) l <;> rfl
/-- The method for the character is called, and the answer is True; without one it is False. -/
def handle (c : V) : M V := do
  let h ← handler c
  ifV h (do let _ ← callK h [] []; return .bool true) (return .bool false)
def HandleAt (c : V) (w : World) (s : S) (y : R V) : Prop := Got (Handler c w s) y fun h s =>
  IfV h w s y (fun s => Got (CallK h [] [] w s) y fun _ s =>
  y = (.ok (.bool true), s)) fun s => y = (.ok (.bool false), s)
theorem handle_iff {c : V} {w s y} : HandleAt c w s y ↔ y = handle c w s := by
  unfold HandleAt handle
  gw
/-- A character is read and handled; true when the loop ends with it -/
def turnOf (input : V) : M (Bool) := do
  let i ← cursor
  if i < 0 then raise assertX else (do let c ← method "read" input [.int 1]; let e ← call "self.is_eol" [c]; ifV e (return true) (do let l ← ownA "self.literal_next" "_PasswordLineEditor"; let ends ← ifV l (do let _ ← call "self.insert_char" [c]; let _ ← keep [("self.literal_next", .bool false)]; return false) (do let f ← call "self.is_eof" [c]; ifV f (do let p ← ownA "self.eof_pressed" "_PasswordLineEditor"; ifV p (return true) (return false)) (do let h ← call "self.handle" [c]; ifV h (return false) (do let _ ← call "self.insert_char" [c]; return false))); if ends = true then return true else (do let f ← call "self.is_eof" [c]; let _ ← keep [("self.eof_pressed", f)]; return false)))
def TurnOf  (input : V) (w : World) (s : S) (y : R (Bool)) : Prop := Got (Cursor w s) y fun i s =>
  (i < 0 → y = (.error assertX, s)) ∧ (¬(i < 0) → Got (Method "read" input [.int 1] [] w s) y fun c s =>
  On (w.ask "self.is_eol" [c] s) y fun e s =>
  IfV e w s y (fun s => y = (.ok true, s)) fun s => Own s "self.literal_next" "_PasswordLineEditor" y fun l =>
  Got (fun z => IfV l w s z (fun s => On (w.ask "self.insert_char" [c] s) z fun _ s =>
  Got (fun z' : R V => z' = (.ok .none, told [("self.literal_next", .bool false)] s)) z fun _ s =>
  z = (.ok false, s)) fun s => On (w.ask "self.is_eof" [c] s) z fun f s =>
  IfV f w s z (fun s => Own s "self.eof_pressed" "_PasswordLineEditor" z fun p =>
  IfV p w s z (fun s => z = (.ok true, s)) fun s => z = (.ok false, s)) fun s => On (w.ask "self.handle" [c] s) z fun h s =>
  IfV h w s z (fun s => z = (.ok false, s)) fun s => On (w.ask "self.insert_char" [c] s) z fun _ s =>
  z = (.ok false, s)) y fun ends s =>
  (ends = true → y = (.ok true, s)) ∧ (¬(ends = true) → On (w.ask "self.is_eof" [c] s) y fun f s =>
  Got (fun z : R V => z = (.ok .none, told [("self.eof_pressed", f)] s)) y fun _ s =>
  y = (.ok false, s)))
theorem turnOf_iff {input : V} {w s y} : TurnOf  input w s y ↔ y = turnOf input w s := by
  unfold TurnOf  turnOf
  gw
def lines_ (input : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let b ← turnOf input
    if b = true then (do let r ← passList; let t ← Ft.joinS [] 0 r.2 []; return .str t) else lines_ input n
def Lines_ (input : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (TurnOf input w s) y fun b s => (b = true → Got (PassList w s) y fun r s => Got (fun z => Ft.JoinS [] s z 0 r.2 []) y fun t s => y = (.ok (.str t), s)) ∧ (¬b = true → Lines_ input w y n s)
theorem lines_iff {i w y} : ∀ n s, Lines_ i w y n s ↔ y = lines_ i n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold Lines_ lines_; rw [bind_run]
    refine got_iff (fun _ => turnOf_iff) fun _ _ => ?_
    rw [ite_run]; refine if_iff ?_ (lines_iff n _)
    simp only [bind_run]; exact got_iff (fun _ => passList_iff) fun _ _ => got_iff (fun _ => Ft.joinS_iff _ _ _) fun _ _ => Iff.rfl
theorem lines_le {i} : ∀ n, Le (lines_ i n) (lines_ i (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (le_refl _) (lines_le n)
/-- readline(input): turn after turn, and then the characters of the password in one text; n is the number of turns. -/
def readLine (n : Nat) (input : V) : M V := lines_ input n
def ReadLineAt (n : Nat) (input : V) (w : World) (s : S) (y : R V) : Prop := Lines_ input w y n s
theorem readLine_iff {n i w s y} : ReadLineAt n i w s y ↔ y = readLine n i w s := lines_iff _ _
theorem readLine_settled (i : V) : Settled fun n => readLine n i := settled lines_le

/-! ### getuser (:412-433) -/
/-- The first variable that is there and not empty -/
def fromVars : List String → M (Option V) | [] => return none | n :: l => do let u ← envGet n .none; ifV u (return some u) (fromVars l)
def FromVars (w : World) (y : R (Option V)) : List String → S → Prop | [], s => y = (.ok none, s) | n :: l, s => Got (EnvGet n .none s) y fun u s => IfV u w s y (fun s => y = (.ok (some u), s)) (FromVars w y l)
theorem fromVars_iff {w y} : ∀ l s, FromVars w y l s ↔ y = fromVars l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold FromVars fromVars; rw [bind_run]; exact got_iff (fun _ => envGet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) (fromVars_iff l)
def userVar : M (Option V) := fromVars ["LOGNAME", "USER", "LNAME", "USERNAME"]
def UserVar (w : World) (s : S) (y : R (Option V)) : Prop := FromVars w y ["LOGNAME", "USER", "LNAME", "USERNAME"] s
theorem userVar_iff {w s y} : UserVar w s y ↔ y = userVar w s := fromVars_iff _ _
/-- `raise ... from e`: the state has the cause under a name of its own. -/
def raiseFrom (x e : X) : M V := fun _ s => (.error x, told [("the cause", excObj e)] s)
def RaiseFrom (x e : X) (_ : World) (s : S) (y : R V) : Prop := y = (.error x, told [("the cause", excObj e)] s)
theorem raiseFrom_iff {x e w s y} : RaiseFrom x e w s y ↔ y = raiseFrom x e w s := Iff.rfl
def noUser : X := builtinX "OSError" [] (cs "No username set in the environment")
/-- The first of the four variables that is not empty, else the name in the entry of the user in the password database; without the module or the entry it is an OSError. -/
def getUser : M V := do
  let u ← userVar
  onSome u (fun v => return v) (tryX (do let _ ← call "import" [st "pwd"]; let i ← call "os.getuid" []; let r ← call "pwd.getpwuid" [i]; nthM r 0) ["ImportError", "KeyError"] (fun e => raiseFrom noUser e))
def GetUserAt  (w : World) (s : S) (y : R V) : Prop := Got (UserVar w s) y fun u s =>
  OnSome u (fun v => y = (.ok v, s)) (Tried (fun x : R V => On (w.ask "import" [st "pwd"] s) x fun _ s =>
  On (w.ask "os.getuid" [] s) x fun i s =>
  On (w.ask "pwd.getpwuid" [i] s) x fun r s =>
  NthAt r 0 w s x) ["ImportError", "KeyError"] y (fun e s => RaiseFrom noUser e w s y) fun v s => y = (.ok v, s))
theorem getUser_iff  {w s y} : GetUserAt  w s y ↔ y = getUser  w s := by
  unfold GetUserAt getUser
  gw
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw