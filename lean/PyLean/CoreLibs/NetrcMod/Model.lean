import PyLean.CoreLibs.Cli.Steps

/-!
Lib/netrc.py, CPython 3.15.2, over an arbitrary world: the file, `os`, `pwd` and `str()` of the file name are any functions of the state, which may
change everything and raise. The dicts `hosts` and `macros` of the object that is made are part of the state.
-/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

def ofStr (s : PStr) : String := String.ofList (s.map Char.ofNat)
/-- A `NetrcParseError`: its attributes and `args`. -/
structure ParseError (V : Type) where
  filename : V
  lineno : V
  msg : V
  args : List V
  deriving DecidableEq, Repr
/-- An exception: a `NetrcParseError`, or any other one. -/
inductive Exc (V : Type) where
  | parse (e : ParseError V)
  | py (e : PyExc)
  deriving DecidableEq, Repr
/-- A value of `hosts`: the empty dict that is there while an entry is read, or (login, account, password). -/
inductive Entry where
  | empty
  | auth (login account password : PStr)
  deriving DecidableEq, Repr
/-- The object, and all else. The name of a macro is None if the text ends after `macdef`. -/
structure St (ω : Type) where
  hosts : List (PStr × Entry) := []
  macros : List (Option PStr × List PStr) := []
  ext : ω
  deriving DecidableEq, Repr
instance {E A : Type} [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)
abbrev M (ω V : Type) := XM (Exc V) (St ω)

/-- `d[k] = v`: a new key goes to the end. -/
def put {K A : Type} [DecidableEq K] (k : K) (v : A) : List (K × A) → List (K × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k, v) :: l else (k', v') :: put k v l

structure World (ω V F : Type) where
  none : V
  str : PStr → V
  int : Nat → V
  /-- `str(v)`, as `%s` makes it. -/
  text : V → M ω V PStr
  /-- `os.path.expanduser("~")`, `os.path.join(p, ".netrc")`. -/
  home : M ω V V
  join : V → M ω V V
  /-- `open(file, encoding=...)` and `__exit__`; `__enter__` gives the file. -/
  open_ : V → PStr → M ω V F
  exit : F → M ω V Unit
  /-- `fp.read(1)`: a character, or none at the end; `fp.readline()`. -/
  read1 : F → M ω V (Option Nat)
  readline : F → M ω V PStr
  /-- `os.name`, `hasattr(os, 'getuid')`. -/
  osName : M ω V PStr
  hasGetuid : M ω V Bool
  /-- `fp.fileno()`, `os.fstat(fd)`: st_uid and st_mode; `os.getuid()`. -/
  fileno : F → M ω V V
  fstat : V → M ω V (Int × Nat)
  getuid : M ω V Int
  /-- `import pwd`, `pwd.getpwuid(uid)[0]`. -/
  importPwd : M ω V Unit
  pwName : Int → M ω V PStr
  /-- `isinstance(e, UnicodeDecodeError)`, `isinstance(e, (ImportError, LookupError))`. -/
  isDecode : Exc V → Bool
  isLookup : Exc V → Bool

section
variable {ω V F : Type} (W : World ω V F)

/-- `NetrcParseError.__init__`, :25-29. -/
def errInit (none msg : V) (filename lineno : Option V) : ParseError V := { filename := filename.getD none, lineno := lineno.getD none, msg, args := [msg] }
/-- `NetrcParseError.__str__`, :31-32. -/
def errStr (e : ParseError V) : M ω V PStr := do
  let m ← W.text e.msg
  let f ← W.text e.filename
  let l ← W.text e.lineno
  return m ++ cs " (" ++ f ++ cs ", line " ++ l ++ cs ")"
/-- `raise NetrcParseError(msg, file, lineno)`. -/
def bad {α : Type} (msg : PStr) (file lineno : V) : M ω V α := raise (.parse (errInit W.none (W.str msg) (some file) (some lineno)))
def fuel {α : Type} : M ω V α := raise (.py .modelFuel)

/-! ### The lexer -/

/-- `_netrclex`, :36-40, but for the file: `lineno` and `pushback`, whose items may be None. -/
structure Lex where
  lineno : Nat
  pushback : List (Option PStr)
  deriving DecidableEq, Repr
def lexInit : Lex := ⟨1, []⟩
def whitespace : List Nat := [10, 9, 13, 32]
/-- All attributes of a `_netrclex`. -/
structure LexObj (F : Type) where
  lineno : Nat
  instream : F
  whitespace : List Nat
  pushback : List (Option PStr)
  deriving DecidableEq, Repr
/-- `_netrclex.__init__`, :36-40. The functions below get the file, and use the constant. -/
def newLexer (fp : F) : LexObj F := ⟨lexInit.lineno, fp, whitespace, lexInit.pushback⟩
/-- `_read_char`, :42-46. -/
def readChar (fp : F) (lx : Lex) : M ω V (Option Nat × Lex) := do
  let c ← W.read1 fp
  return (c, if c = some 10 then { lx with lineno := lx.lineno + 1 } else lx)
/-- The loop of :58-63, after a quote: up to the next one, or the end. At most `n` passes. -/
def quoted (fp : F) : Nat → PStr → Lex → M ω V (Option PStr × Lex)
  | 0, _, _ => fuel
  | n + 1, token, lx => do
    let (ch, lx) ← readChar W fp lx
    match ch with
    | none => return (some token, lx)
    | some c =>
      if c = 34 then return (some token, lx)
      else if c = 92 then do let (c, lx) ← readChar W fp lx; quoted fp n (token ++ c.toList) lx
      else quoted fp n (token ++ [c]) lx
/-- The loop of :68-73, up to white space or the end. -/
def bare (fp : F) : Nat → PStr → Lex → M ω V (Option PStr × Lex)
  | 0, _, _ => fuel
  | n + 1, token, lx => do
    let (ch, lx) ← readChar W fp lx
    match ch with
    | none => return (some token, lx)
    | some c =>
      if c ∈ whitespace then return (some token, lx)
      else if c = 92 then do let (c, lx) ← readChar W fp lx; bare fp n (token ++ c.toList) lx
      else bare fp n (token ++ [c]) lx
/-- The outer loop, :53-74. `n` bounds the passes of each loop. -/
def scan (fp : F) (n : Nat) : Nat → Lex → M ω V (Option PStr × Lex)
  | 0, _ => fuel
  | k + 1, lx => do
    let (ch, lx) ← readChar W fp lx
    match ch with
    | none => return (none, lx)
    | some c =>
      if c ∈ whitespace then scan fp n k lx
      else if c = 34 then quoted W fp n [] lx
      else if c = 92 then do let (c, lx) ← readChar W fp lx; bare W fp n c.toList lx
      else bare W fp n [c] lx
/-- `get_token`, :48-74. -/
def getToken (fp : F) (n : Nat) (lx : Lex) : M ω V (Option PStr × Lex) :=
  match lx.pushback with
  | t :: l => return (t, { lx with pushback := l })
  | [] => scan W fp n n lx
/-- `push_token`, :76-77. -/
def pushToken (t : Option PStr) (lx : Lex) : Lex := { lx with pushback := lx.pushback ++ [t] }

/-! ### The parser -/

def setHost (k : PStr) (v : Entry) : M ω V Unit := fun s => (.ok (), { s with hosts := put k v s.hosts })
def setMacro (k : Option PStr) (v : List PStr) : M ω V Unit := fun s => (.ok (), { s with macros := put k v s.macros })
/-- `repr` of a str. -/
def repr (s : PStr) : PStr := UnicodeObj.unicodeRepr s
/-- The `KeyError` for the name of a macro. -/
def keyErr (k : Option PStr) : PyExc := .keyError (match k with | none => "None" | some k => ofStr (repr k))
/-- `self.macros[k].append(line)`. -/
def addLine (k : Option PStr) (line : PStr) : M ω V Unit := fun s => match s.macros.lookup k with
  | some l => (.ok (), { s with macros := put k (l ++ [line]) s.macros })
  | none => (.error (.py (keyErr k)), s)

/-- The lines of a macro, :113-124. -/
def macroLines (file : V) (fp : F) (name : Option PStr) (lineno : Nat) : Nat → M ω V Unit
  | 0 => fuel
  | n + 1 => do
    let line ← W.readline fp
    if line = [] then bad W (cs "Macro definition missing null line terminator.") file (W.int lineno)
    else if line = [10] then return ()
    else do addLine name line; macroLines file fp name lineno n
/-- The tokens of an entry, :136-155, until it is stored. -/
def follow (file : V) (fp : F) (n : Nat) (name : PStr) : Nat → Lex → PStr → PStr → PStr → M ω V Lex
  | 0, _, _, _, _ => fuel
  | k + 1, lx, login, account, password => do
    let prev := lx.lineno
    let (tt, lx) ← getToken W fp n lx
    if tt.any (·.head? = some 35) then do
      if lx.lineno = prev then do let _ ← W.readline fp; follow file fp n name k lx login account password
      else follow file fp n name k lx login account password
    else if tt ∈ [none, some (cs "machine"), some (cs "default"), some (cs "macdef")] then do
      setHost name (.auth login account password)
      return pushToken tt lx
    else if tt = some (cs "login") ∨ tt = some (cs "user") then do
      let (t, lx) ← getToken W fp n lx
      follow file fp n name k lx (t.getD []) account password
    else if tt = some (cs "account") then do
      let (t, lx) ← getToken W fp n lx
      follow file fp n name k lx login (t.getD []) password
    else if tt = some (cs "password") then do
      let (t, lx) ← getToken W fp n lx
      follow file fp n name k lx login account (t.getD [])
    else bad W (cs "bad follower token " ++ repr (tt.getD [])) file (W.int lx.lineno)
/-- :130-155, for the name after `machine` or `default`. -/
def host (file : V) (fp : F) (n : Nat) (tt : PStr) (name : Option PStr) (lx : Lex) : M ω V Lex :=
  match name with
  | none | some [] => bad W (cs "missing " ++ repr tt ++ cs " name") file (W.int lx.lineno)
  | some name => do setHost name .empty; follow W file fp n name n lx [] [] []
/-- The loop of :96-155. -/
def top (file : V) (fp : F) (n : Nat) : Nat → Lex → M ω V Unit
  | 0, _ => fuel
  | k + 1, lx => do
    let saved := lx.lineno
    let (tt, lx) ← getToken W fp n lx
    match tt with
    | none => return ()
    | some tt =>
      if tt.head? = some 35 then do
        if lx.lineno = saved ∧ tt.length = 1 then do let _ ← W.readline fp; top file fp n k lx
        else top file fp n k lx
      else if tt = cs "machine" then do
        let (name, lx) ← getToken W fp n lx
        let lx ← host W file fp n tt name lx
        top file fp n k lx
      else if tt = cs "default" then do
        let lx ← host W file fp n tt (some (cs "default")) lx
        top file fp n k lx
      else if tt = cs "macdef" then do
        let (name, lx) ← getToken W fp n lx
        setMacro name []
        macroLines W file fp name lx.lineno n
        top file fp n k lx
      else bad W (cs "bad toplevel token " ++ repr tt) file (W.int lx.lineno)

/-! ### The security check -/

/-- `_can_security_check`, :10-12. -/
def canCheck : M ω V Bool := do
  if (← W.osName) = cs "posix" then W.hasGetuid else return false
/-- `_getpwuid`, :15-20. -/
def getpw (uid : Int) : M ω V PStr :=
  tryX (do W.importPwd; W.pwName uid) fun e => if W.isLookup e then some (pure (cs ("uid " ++ toString uid))) else none
/-- `_security_check`, :164-177. -/
def security (fp : F) : M ω V Unit := do
  let fd ← W.fileno fp
  let (owner, mode) ← W.fstat fd
  let me ← W.getuid
  if owner ≠ me then do
    let fowner ← getpw W owner
    let user ← getpw W me
    raise (.parse (errInit W.none (W.str (cs "~/.netrc file owner (" ++ fowner ++ cs ") does not match current user (" ++ user ++ cs ")")) none none))
  -- `S_IRWXG | S_IRWXO`
  else if mode &&& 0o77 ≠ 0 then
    raise (.parse (errInit W.none (W.str (cs "~/.netrc access too permissive: access permissions must restrict access to only the owner")) none none))
  else return ()
/-- `entry[0]`. -/
def login0 : Entry → M ω V PStr
  | .empty => raise (.py (.keyError "0"))
  | .auth l _ _ => pure l
/-- :158-162. -/
def checkHosts (fp : F) : List Entry → M ω V Unit
  | [] => return ()
  | e :: l => do
    let u ← login0 e
    if u ≠ cs "anonymous" then security W fp else checkHosts fp l
/-- `netrc._parse`, :94-162. -/
def parse (n : Nat) (file : V) (fp : F) (dflt : Bool) : M ω V Unit := do
  top W file fp n n lexInit
  if ← canCheck W then
    if dflt then (fun s => checkHosts W fp (s.hosts.map (·.2)) s) else return ()
  else return ()

/-! ### The methods -/

/-- `with open(file, encoding=enc) as fp: self._parse(file, fp, default_netrc)`. -/
def readWith (n : Nat) (file : V) (dflt : Bool) (enc : PStr) : M ω V Unit := do
  let fp ← W.open_ file enc
  finallyX (parse W n file fp dflt) (W.exit fp)
/-- `netrc.__init__`, :81-92; `none` is None. -/
def init (n : Nat) (file : Option V) : M ω V Unit := do
  let f ← (match file with
    | some f => pure f
    | none => do let h ← W.home; W.join h)
  (fun s => (.ok (), { s with hosts := [], macros := [] }) : M ω V Unit)
  tryX (readWith W n f file.isNone (cs "utf-8")) fun e => if W.isDecode e then some (readWith W n f file.isNone (cs "locale")) else none
end

/-- `authenticators`, :179-186, for a str. -/
def authenticators (hosts : List (PStr × Entry)) (host : PStr) : Option Entry :=
  match hosts.lookup host with
  | some e => some e
  | none => hosts.lookup (cs "default")

/-- The text for a host, :191-196. -/
def hostText : PStr × Entry → Except PyExc PStr
  | (_, .empty) => .error (.keyError "0")
  | (h, .auth l a p) => .ok (cs "machine " ++ h ++ cs "\n\tlogin " ++ l ++ cs "\n" ++ (if a ≠ [] then cs "\taccount " ++ a ++ cs "\n" else []) ++ cs "\tpassword " ++ p ++ cs "\n")
/-- The text for a macro, :197-201. -/
def macroText : Option PStr × List PStr → PStr
  | (m, lines) => cs "macdef " ++ m.getD (cs "None") ++ cs "\n" ++ lines.flatten ++ cs "\n"
def hostTexts : List (PStr × Entry) → Except PyExc PStr
  | [] => .ok []
  | h :: l => do let a ← hostText h; let b ← hostTexts l; return a ++ b
/-- `__repr__`, :188-202. -/
def reprOf (hosts : List (PStr × Entry)) (macros : List (Option PStr × List PStr)) : Except PyExc PStr := do
  let h ← hostTexts hosts
  return h ++ (macros.map macroText).flatten
end PyLean.CoreLibs.NetrcMod
