import PyLean.TextLibs.Tb.World
import PyLean.UnicodeObj.Ctype

/-!
Lib/cmd.py, CPython 3.15.2: the bodies. `U` is everything that can change, the attributes of the object too, and `O` the type of the objects that a body only passes on. What a body calls on `self` can be
overridden, so it is a step, as are the attributes, `readline`, `input`, the files and `__doc__`.
-/

namespace PyLean.TextLibs.Cm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

structure World (U O : Type) where
  none : O
  isNone : O → Bool
  /-- A text as an object, and a new empty list -/
  ofT : T → O
  nil : O
  truth : O → M U Bool
  /-- `str(x)` -/
  text : O → M U T
  /-- `getattr(self, name)`, `self.name = x`, and an attribute that is a text -/
  attr : T → M U O
  set : T → O → M U Unit
  txt : T → M U T
  isAttr : PyExc → Bool
  isImport : PyExc → Bool
  isIndex : PyExc → Bool
  isEof : PyExc → Bool
  /-- `sys.stdin`, `sys.stdout` -/
  sysIn : M U O
  sysOut : M U O
  /-- `self.stdout.write(t)`, `self.stdout.flush()`, `self.stdin.readline()`, `input(prompt)` -/
  out : T → M U Unit
  flush : M U Unit
  readline : M U T
  input : T → M U T
  /-- `self.use_rawinput`, if it is true -/
  raw : M U Bool
  /-- `self.cmdqueue.pop(0)` if there is an item -/
  pop : M U (Option T)
  /-- `import readline` and its functions -/
  imp : M U Unit
  getCompleter : M U O
  setCompleter : O → M U Unit
  backend : M U T
  bind : T → M U Unit
  buffer : M U T
  beg : M U Int
  end_ : M U Int
  /-- The methods of `self` -/
  preloop : M U Unit
  postloop : M U Unit
  precmd : T → M U T
  onecmd : T → M U O
  postcmd : O → T → M U O
  parse : T → M U (Option T × Option T × T)
  emptyline : M U O
  default_ : T → M U O
  names : M U (List T)
  cnames : List T → M U (List T)
  topics : T → List T → Int → Int → M U Unit
  columns : List T → Int → M U Unit
  /-- `self.identchars`, and `hasattr(self, 'do_shell')` -/
  ident : T
  shell : M U Bool
  /-- `f(arg)`, `f(text, line, begidx, endidx)`, `f()`, `x[i]` -/
  call : O → Option T → M U O
  comp : O → T → T → Int → Int → M U O
  call0 : O → M U Unit
  item : O → Int → M U O
  /-- `dir(self.__class__)`, `from inspect import cleandoc`, `x.__doc__`, `cleandoc(x)`, `self.nohelp % (arg,)` -/
  dir : M U (List T)
  impInspect : M U Unit
  doc : O → M U O
  clean : O → M U T
  nohelp : T → M U T

section
variable {U O : Type} (W : World U O)

/-- `except <kind>:` with the body `k` -/
def on {α : Type} (p : PyExc → Bool) (k : M U α) (e : PyExc) : Option (M U α) := if p e = true then some k else .none

/-- `if x is not None: self.n = x else: self.n = alt`, :90-97 -/
def put (n : T) (x : O) (alt : M U O) : M U Unit := if W.isNone x = false then W.set n x else do W.set n (← alt)
/-- `Cmd.__init__(completekey, stdin, stdout)`, :79-99 -/
def init (key stdin stdout : O) : M U Unit := do
  put W (cs "stdin") stdin W.sysIn
  put W (cs "stdout") stdout W.sysOut
  W.set (cs "cmdqueue") W.nil
  W.set (cs "completekey") key

/-- `self.use_rawinput and self.completekey`, :109, :153 -/
def rawKey : M U Bool := do
  if (← W.raw) = true then return decide ((← W.txt (cs "completekey")) ≠ []) else return false
/-- The command for `readline`, :114-121 -/
def command : M U T := do
  if (← W.backend) = cs "editline" then
    if (← W.txt (cs "completekey")) = cs "tab" then return cs "bind ^I rl_complete"
    else return cs "bind " ++ (← W.txt (cs "completekey")) ++ cs " rl_complete"
  else return (← W.txt (cs "completekey")) ++ cs ": complete"
def setup : M U Unit := do
  W.imp
  W.set (cs "old_completer") (← W.getCompleter)
  W.setCompleter (← W.attr (cs "complete"))
  W.bind (← command W)
/-- `line.rstrip('\r\n')` -/
def chomp (s : T) : T := (s.reverse.dropWhile fun c => c = 10 ∨ c = 13).reverse
/-- The next line, :132-147 -/
def nextLine : M U T := do
  match ← W.pop with
  | some l => return l
  | .none =>
    if (← W.raw) = true then tryX (do W.input (← W.txt (cs "prompt"))) (on W.isEof (return cs "EOF"))
    else
      W.out (← W.txt (cs "prompt"))
      W.flush
      let l ← W.readline
      if l = [] then return cs "EOF" else return chomp l
/-- `while not stop:`, whose first pass is always made, :130-150 -/
def loop : Nat → M U Unit
  | 0 => raise .modelFuel
  | n + 1 => do
    let l ← nextLine W
    let l ← W.precmd l
    let s ← W.onecmd l
    let s ← W.postcmd s l
    if (← W.truth s) = true then return () else loop n
def restore : M U Unit := do
  if (← rawKey W) = true then tryX (do W.imp; W.setCompleter (← W.attr (cs "old_completer"))) (on W.isImport (return ()))
/-- :110-124 -/
def trySetup (b : Bool) : M U Unit := if b = true then tryX (setup W) (on W.isImport (return ())) else return ()
/-- What is inside of `try:`, :126-151 -/
def setIntro (intro : O) : M U Unit := if W.isNone intro = false then W.set (cs "intro") intro else return ()
def showIntro : M U Unit := do
  if (← W.truth (← W.attr (cs "intro"))) = true then W.out ((← W.text (← W.attr (cs "intro"))) ++ cs "\n") else return ()
def body (n : Nat) (intro : O) : M U Unit := do
  setIntro W intro
  showIntro W
  loop W n
  W.postloop
/-- `Cmd.cmdloop(intro)`, :101-158, with at most `n` lines -/
def cmdloop (n : Nat) (intro : O) : M U Unit := do
  W.preloop
  let b ← rawKey W
  trySetup W b
  finallyX (body W n intro) (restore W)

/-- `precmd`, `postcmd`, `preloop`, `postloop`, :161-181 -/
def precmd (line : T) : M U T := return line
def postcmd (stop : O) (_line : T) : M U O := return stop
def preloop : M U Unit := return ()
def postloop : M U Unit := return ()

def lstrip (s : T) : T := s.dropWhile UnicodeObj.isSpace
def strip (s : T) : T := (lstrip (lstrip s).reverse).reverse
/-- `while i < n and line[i] in self.identchars: i = i+1`, :199 -/
def scan (id : T) : T → Nat
  | [] => 0
  | c :: r => if c ∈ id then scan id r + 1 else 0
/-- `Cmd.parseline(line)`, :183-201 -/
def cutAt (l : T) : Option T × Option T × T := (some (l.take (scan W.ident l)), some (strip (l.drop (scan W.ident l))), l)
def parseline (line : T) : M U (Option T × Option T × T) := do
  match strip line with
  | [] => return (.none, .none, [])
  | c :: r =>
    if c = 63 then return cutAt W (cs "help " ++ r)
    if c = 33 then
      if (← W.shell) = true then return cutAt W (cs "shell " ++ r) else return (.none, .none, c :: r)
    return cutAt W (c :: r)
/-- `getattr(self, name, None)` -/
def getOr (name : T) : M U O := tryX (W.attr name) (on W.isAttr (return W.none))
/-- `Cmd.onecmd(line)`, :203-227 -/
def onecmd (line : T) : M U O := do
  let (cmd, arg, line) ← W.parse line
  if line = [] then W.emptyline else
  match cmd with
  | .none => W.default_ line
  | some cmd =>
    W.set (cs "lastcmd") (W.ofT line)
    if line = cs "EOF" then W.set (cs "lastcmd") (W.ofT [])
    if cmd = [] then W.default_ line else
    let f ← getOr W (cs "do_" ++ cmd)
    if W.isNone f = true then W.default_ line else W.call f arg
/-- `Cmd.emptyline()`, :229-237 -/
def emptyline : M U O := do
  if (← W.txt (cs "lastcmd")) ≠ [] then W.onecmd (← W.txt (cs "lastcmd")) else return W.none
/-- `Cmd.default(line)`, :239-246 -/
def default_ (line : T) : M U Unit := W.out (cs "*** Unknown syntax: " ++ line ++ cs "\n")
/-- `Cmd.completedefault(*ignored)`, :248-255 -/
def completedefault : M U (List T) := return []
/-- `[a[len(p):] for a in names if a.startswith(p)]` -/
def withPrefix (p : T) (names : List T) : List T := (names.filter fun a => p.isPrefixOf a).map fun a => a.drop p.length
/-- `Cmd.completenames(text, *ignored)`, :257-259; `a[3:]` there -/
def completenames (text : T) : M U (List T) := do
  return ((← W.names).filter fun a => (cs "do_" ++ text).isPrefixOf a).map (·.drop 3)
/-- The function to ask, :274-284 -/
def compfunc (line : T) (b : Int) : M U O :=
  if b > 0 then do
    let x ← W.parse line
    match x.1 with
    | .none | some [] => W.attr (cs "completedefault")
    | some cmd => tryX (W.attr (cs "complete_" ++ cmd)) (on W.isAttr (W.attr (cs "completedefault")))
  else W.attr (cs "completenames")
/-- `Cmd.complete(text, state)`, :261-289 -/
def complete (text : T) (state : Int) : M U O := do
  if state = 0 then
    W.imp
    let orig ← W.buffer
    let line := lstrip orig
    let stripped : Int := orig.length - line.length
    let b := (← W.beg) - stripped
    let e := (← W.end_) - stripped
    let f ← compfunc W line b
    W.set (cs "completion_matches") (← W.comp f text line b e)
  tryX (do W.item (← W.attr (cs "completion_matches")) state) (on W.isIndex (return W.none))
/-- `Cmd.get_names()`, :291-294 -/
def getNames : M U (List T) := W.dir
/-- The set of these texts -/
def dedup : List T → List T
  | [] => []
  | a :: r => if a ∈ r then dedup r else a :: dedup r
/-- `sorted(l)`, by insertion: any sort gives this list, because texts that are equal are the same -/
def insert (a : T) : List T → List T
  | [] => [a]
  | b :: r => if a ≤ b then a :: b :: r else b :: insert a r
def sorted : List T → List T
  | [] => []
  | a :: r => insert a (sorted r)
/-- `Cmd.complete_help(*args)`, :296-300, for at least one argument. The order of the list there is that of a set; here it is sorted. -/
def completeHelp (text : T) (rest : List T) : M U (List T) := do
  let commands ← W.cnames (text :: rest)
  let topics := ((← W.names).filter fun a => (cs "help_" ++ text).isPrefixOf a).map (·.drop 5)
  return sorted (dedup (commands ++ topics))

/-- `do_help(arg)` for an `arg` that is not empty, :304-321 -/
def helpOne (arg : T) : M U Unit := do
  match ← tryX (do return some (← W.attr (cs "help_" ++ arg))) (on W.isAttr (return .none)) with
  | some f => W.call0 f
  | .none =>
    W.impInspect
    let done ← tryX (do
      let d ← W.clean (← W.doc (← W.attr (cs "do_" ++ arg)))
      if d ≠ [] then
        W.out (d ++ cs "\n")
        return true
      else return false) (on W.isAttr (return false))
    if done = false then W.out ((← W.nohelp arg) ++ cs "\n")
/-- The loop over the names, :333-345: the commands with and without help, and the topics that are left -/
def helpLoop : List T → T → List T → M U (List T × List T × List T)
  | [], _, topics => return ([], [], topics)
  | n :: r, prev, topics => do
    if n.take 3 = cs "do_" then
      if n = prev then helpLoop r prev topics else
      let cmd := n.drop 3
      if cmd ∈ topics then
        let (d, u, t) ← helpLoop r n (topics.filter (· ≠ cmd))
        return (cmd :: d, u, t)
      else
        let b ← W.truth (← W.doc (← W.attr n))
        let (d, u, t) ← helpLoop r n topics
        return if b = true then (cmd :: d, u, t) else (d, cmd :: u, t)
    else helpLoop r prev topics
def helpAll : M U Unit := do
  let names ← W.names
  let topics := dedup ((names.filter fun n => n.take 5 = cs "help_").map (·.drop 5))
  let (d, u, t) ← helpLoop W (sorted names) [] topics
  W.out ((← W.txt (cs "doc_leader")) ++ cs "\n")
  W.topics (← W.txt (cs "doc_header")) d 15 80
  W.topics (← W.txt (cs "misc_header")) (sorted t) 15 80
  W.topics (← W.txt (cs "undoc_header")) u 15 80
/-- `Cmd.do_help(arg)`, :302-349 -/
def doHelp (arg : T) : M U Unit := if arg ≠ [] then helpOne W arg else helpAll W
/-- `ruler * n` -/
def times (n : Nat) (s : T) : T := (List.replicate n s).flatten
/-- `Cmd.print_topics(header, cmds, cmdlen, maxcol)`, :351-357 -/
def printTopics (header : T) (cmds : List T) (maxcol : Int) : M U Unit := do
  if cmds ≠ [] then
    W.out (header ++ cs "\n")
    if (← W.txt (cs "ruler")) ≠ [] then W.out (times header.length (← W.txt (cs "ruler")) ++ cs "\n")
    W.columns cmds (maxcol - 1)
    W.out (cs "\n")
end

/-! ### `columnize`, :359-414 -/

/-- The loop over the rows of a column, :384-390: the longest of the items from `i` in steps of one, for `k` rows -/
def colWidth (l : List T) (i : Nat) : Nat → Nat → Nat
  | 0, w => w
  | k + 1, w => match l[i]? with
    | none => w
    | some x => colWidth l (i + 1) k (max w x.length)
/-- The loop over the columns, :383-394: the widths and `totwidth`, which stops when that is over `width` -/
def cols (l : List T) (width : Int) (nrows : Nat) : Nat → Nat → Int → List Nat × Int
  | 0, _, tot => ([], tot)
  | k + 1, col, tot =>
    let w := colWidth l (nrows * col) nrows 0
    let tot := tot + w + 2
    if tot > width then ([w], tot) else let r := cols l width nrows k (col + 1) tot; (w :: r.1, r.2)
/-- The loop over the numbers of rows, :379-400: the first that fits, else one column -/
def pick (l : List T) (width : Int) : Nat → Nat → Nat × Nat × List Nat
  | 0, _ => (l.length, 1, [0])
  | k + 1, nrows =>
    let ncols := (l.length + nrows - 1) / nrows
    let r := cols l width nrows ncols 0 (-2)
    if r.2 ≤ width then (nrows, ncols, r.1) else pick l width k (nrows + 1)
def joinT (sep : T) : List T → T
  | [] => []
  | [a] => a
  | a :: b :: r => a ++ sep ++ joinT sep (b :: r)
def ljust (x : T) (w : Nat) : T := x ++ List.replicate (w - x.length) 32
/-- `texts[col].ljust(colwidths[col])` for each col; there are not more texts than widths -/
def pad : List T → List Nat → List T
  | x :: r, w :: ws => ljust x w :: pad r ws
  | l, _ => l
/-- One line, :402-414 -/
def row (l : List T) (nrows ncols : Nat) (ws : List Nat) (r : Nat) : T :=
  let texts := (List.range ncols).map fun c => (l[r + nrows * c]?).getD []
  joinT (cs "  ") (pad (texts.reverse.dropWhile (· = [])).reverse ws)
def layout (l : List T) (width : Int) : List T :=
  let (nrows, ncols, ws) := pick l width (l.length - 1) 1
  (List.range nrows).map (row l nrows ncols ws)
def writeAll {U O : Type} (W : World U O) : List T → M U Unit
  | [] => return ()
  | l :: r => do W.out (l ++ cs "\n"); writeAll W r
def natT (n : Nat) : T := cs (toString n)
/-- `Cmd.columnize(list, displaywidth)`; `none` is an item that is no text -/
def columnize {U O : Type} (W : World U O) (l : List (Option T)) (width : Int) : M U Unit :=
  if l = [] then W.out (cs "<empty>\n") else
  let bad := (List.range l.length).filter fun i => l[i]? = some none
  if bad ≠ [] then raise (.typeError ("list[i] not a string for i in " ++ String.ofList ((joinT (cs ", ") (bad.map natT)).map Char.ofNat))) else
  let l := l.map (·.getD [])
  match l with
  | [x] => W.out (x ++ cs "\n")
  | l => writeAll W (layout l width)
end PyLean.TextLibs.Cm
