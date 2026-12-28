import PyLean.TextLibs.Mb.File

/-!
Bodies of the message classes of Lib/mailbox.py:1572-1999, CPython 3.15.2, over the headers of `email.message.Message` with the policy compat32. The parser of `email`, the clock and `float` are steps.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- The value of a header: a str, or an `email.header.Header`, which is made of a text with surrogates under the name of its header -/
inductive HV | s (t : T) | h (name t : T) deriving DecidableEq
/-- What every `email.message.Message` has: headers, the "From " line, and all other attributes (payload, charset, ...) as one value -/
structure Base (R : Type) where
  headers : List (T × HV)
  unixfrom : Option T
  rest : R
  deriving DecidableEq
/-- plain: `Message`; mbox: `_mboxMMDFMessage`, `mboxMessage` and `MMDFMessage` -/
inductive Kind | plain | maildir | mbox | mh | babyl deriving DecidableEq
/-- An item of a list of sequences or labels: a str, or an object of another type -/
inductive Item | s (t : T) | o (ty : T) (id : Nat) deriving DecidableEq
/-- A message object. A field that is of another class is no attribute of it. -/
structure Msg (D R : Type) where
  kind : Kind
  base : Base R
  subdir : T
  info : T
  date : Option D
  from_ : T
  seqs : List Item
  labels : List Item
  visible : Base R
  deriving DecidableEq
structure MsgW (U D C R : Type) where
  /-- A new `email.message.Message()` -/
  fresh : Base R
  /-- `str.lower`, `str.split()` and `validate_header_name` -/
  lower : T → T
  words : T → List T
  valid : T → Py Unit
  /-- `email.message_from_bytes`, `message_from_string`, `message_from_file` and `message_from_binary_file`; files are numbers. `hasattr(message, "read")` -/
  fromBytes : B → M U (Base R)
  fromString : T → M U (Base R)
  fromFile : Nat → M U (Base R)
  fromBinary : Nat → M U (Base R)
  hasRead : Nat → M U Bool
  /-- The identity of an object that `Message(...)` makes -/
  new : M U Nat
  now : M U D
  float : D → M U D
  dateText : D → T
  gmtime : Option D → M U C
  asctime : C → M U T
  /-- `time.strptime(text, format)` -/
  strptime : T → T → M U C
  timegm : C → M U D
  isA : String → PyExc → Bool
/-- What a message is made of, by its type: a message of email that is none of this module, one of this module, bytes, a str, an `io.TextIOWrapper`, None, or an object of any other type, whose text `ty` is -/
inductive Src (D R : Type) | email (b : Base R) | msg (m : Msg D R) | bytes (b : B) | str (t : T) | text (f : Nat) | none_ | obj (n : Nat) (ty : T)
  deriving DecidableEq

def surr (t : T) : Bool := t.any fun c => 0xD800 ≤ c && c < 0xE000
def insertN (x : Nat) : T → T | [] => [x] | y :: r => if x ≤ y then x :: y :: r else y :: insertN x r
/-- `''.join(sorted(t))` -/
def sortN (t : T) : T := t.foldr insertN []
/-- The characters of a set, in some order: only their sorted text is used -/
def uniq (t : T) : T := t.eraseDups

section
variable {U D C R : Type} (W : MsgW U D C R)
abbrev MM (U D R α : Type) := M (Msg D R × U) α

/-! ### Headers (Lib/email/message.py and Lib/email/_policybase.py, compat32) -/

def fetch (k : T) : HV → HV | .s t => if surr t = true then .h k t else .s t | v => v
def getB (b : Base R) (name : T) : Option HV := (b.headers.find? fun p => W.lower p.1 = W.lower name).map fun p => fetch p.1 p.2
def hasB (b : Base R) (name : T) : Bool := b.headers.any fun p => W.lower p.1 = W.lower name
def delB (b : Base R) (name : T) : Base R := { b with headers := b.headers.filter fun p => W.lower p.1 ≠ W.lower name }
def putB (b : Base R) (name : T) (v : HV) : Py (Base R) := do W.valid name; return { b with headers := b.headers ++ [(name, v)] }
def replaceIn (name : T) (v : HV) : List (T × HV) → Py (List (T × HV))
  | [] => .error (.named "KeyError" (Zf.str (UnicodeObj.unicodeRepr (W.lower name))))
  | p :: r => if W.lower p.1 = W.lower name then do W.valid p.1; return (p.1, v) :: r else do return p :: (← replaceIn name v r)
def replaceB (b : Base R) (name : T) (v : HV) : Py (Base R) := do return { b with headers := ← replaceIn W name v b.headers }
/-- `a + b` -/
def addHV : HV → HV → Py T
  | .s a, .s b => .ok (a ++ b)
  | .s _, .h _ _ => .error (.typeError "can only concatenate str (not \"Header\") to str")
  | .h _ _, .s _ => .error (.typeError "unsupported operand type(s) for +: 'Header' and 'str'")
  | .h _ _, .h _ _ => .error (.typeError "unsupported operand type(s) for +: 'Header' and 'Header'")
/-- `try: self.replace_header(name, v) except KeyError: self.add_header(name, v)` -/
def store (name : T) (v : T) : MM U D R Unit := do
  let s ← self_
  let b ← catch_ (W.isA "KeyError") (lift (replaceB W s.base name (.s v))) fun _ => lift (putB W s.base name (.s v))
  set_ fun s => { s with base := b }

/-! ### `MaildirMessage`, :1614-1672 -/

def mdFlags (m : Msg D R) : T := if (cs "2,").isPrefixOf m.info = true then m.info.drop 2 else []
def setSubdir (t : T) : MM U D R Unit := if t = cs "new" ∨ t = cs "cur" then set_ fun s => { s with subdir := t } else raise (.valueError (Zf.str (cs "subdir must be 'new' or 'cur': " ++ t)))
def mdSet (f : T) : MM U D R Unit := set_ fun s => { s with info := cs "2," ++ sortN f }
def mdAdd (f : T) : MM U D R Unit := do mdSet (uniq (mdFlags (← self_) ++ f))
def mdRemove (f : T) : MM U D R Unit := do
  let l := mdFlags (← self_)
  if l ≠ [] then mdSet ((uniq l).filter fun c => c ∉ f)
def setDate (d : D) : MM U D R Unit := do
  let x ← catch_ (W.isA "ValueError") (low (W.float d)) fun _ => raise (.typeError (Zf.str (cs "can't convert to float: " ++ W.dateText d)))
  set_ fun s => { s with date := some x }
/-- `set_info`: a str, or the text of the type of something else -/
def setInfo (i : T ⊕ T) : MM U D R Unit := match i with
  | .inl t => set_ fun s => { s with info := t }
  | .inr ty => raise (.typeError (Zf.str (cs "info must be a string: " ++ ty)))

/-! ### `_mboxMMDFMessage`, :1732-1777 -/

inductive Time (C : Type) | none_ | now | at_ (c : C)
def setFrom (f : T) (t : Time C) : MM U D R Unit := do
  let f ← (match t with
    | .none_ => pure f
    | .now => do let c ← low (W.gmtime none); let a ← low (W.asctime c); return f ++ 32 :: a
    | .at_ c => do let a ← low (W.asctime c); return f ++ 32 :: a)
  set_ fun s => { s with from_ := f }
def mbFlags (m : Msg D R) : Py T := addHV ((getB W m.base (cs "Status")).getD (.s [])) ((getB W m.base (cs "X-Status")).getD (.s []))
/-- The letters of `l` that are in the flags, in the order of `l` -/
def pick (l f : T) : T := l.filter fun c => c ∈ f
def mbSet (f : T) : MM U D R Unit := do
  store W (cs "Status") (pick (cs "RO") f)
  store W (cs "X-Status") (pick (cs "DFA") f ++ sortN ((uniq f).filter fun c => c ∉ cs "RODFA"))
def mbAdd (f : T) : MM U D R Unit := do mbSet W (uniq ((← lift (mbFlags W (← self_))) ++ f))
def mbRemove (f : T) : MM U D R Unit := do
  let s ← self_
  if hasB W s.base (cs "Status") = true ∨ hasB W s.base (cs "X-Status") = true then mbSet W ((uniq (← lift (mbFlags W s))).filter fun c => c ∉ f)

/-! ### `MHMessage`, :1845-1866, and `BabylMessage`, :1918-1958 -/

def addSeq (x : Item) : MM U D R Unit := match x with
  | .s t => set_ fun s => { s with seqs := if x ∈ s.seqs then s.seqs else s.seqs ++ [x] }
  | .o ty _ => raise (.typeError (Zf.str (cs "sequence type must be str: " ++ ty)))
def removeSeq (x : Item) : MM U D R Unit := set_ fun s => { s with seqs := s.seqs.erase x }
/-- `list(l)` gives the items or raises. -/
def setSeqs (l : Py (List Item)) : MM U D R Unit := do let l ← lift l; set_ fun s => { s with seqs := l }
def addLabel (x : Item) : MM U D R Unit := match x with
  | .s t => set_ fun s => { s with labels := if x ∈ s.labels then s.labels else s.labels ++ [x] }
  | .o ty _ => raise (.typeError (Zf.str (cs "label must be a string: " ++ ty)))
def removeLabel (x : Item) : MM U D R Unit := set_ fun s => { s with labels := s.labels.erase x }
def setLabels (l : Py (List Item)) : MM U D R Unit := do let l ← lift l; set_ fun s => { s with labels := l }
def eachM {α : Type} (f : α → MM U D R Unit) : List α → MM U D R Unit | [] => return () | x :: l => do f x; eachM f l
/-- One header of the visible ones, :1951-1955 -/
def renew (k : T) : MM U D R Unit := do
  let s ← self_
  match getB W s.base k with
  | some v => do let b ← lift (replaceB W s.visible k v); set_ fun s => { s with visible := b }
  | none => set_ fun s => { s with visible := delB W s.visible k }
/-- One of the six names, :1956-1958 -/
def show_ (k : T) : MM U D R Unit := do
  let s ← self_
  match getB W s.base k with
  | some v => if hasB W s.visible k = true then return () else do let b ← lift (putB W s.visible k v); set_ fun s => { s with visible := b }
  | none => return ()
def shown : List T := [cs "Date", cs "From", cs "Reply-To", cs "To", cs "CC", cs "Subject"]
def updateVisible : MM U D R Unit := do
  eachM (renew W) ((← self_).visible.headers.map (·.1))
  eachM (show_ W) shown

/-! ### The conversions: the state is the message that is told, `m` the one that tells. -/

def when (c : Bool) (m : MM U D R Unit) : MM U D R Unit := if c = true then m else return ()
def item (s : String) : Item := .s (cs s)
/-- :1674-1712 -/
def fromMaildir (m : Msg D R) (d : D) : Kind → MM U D R Unit
  | .maildir => do mdSet (mdFlags m); setSubdir m.subdir; setDate W d
  | .mbox => do
    let f := mdFlags m
    when (83 ∈ f) (mbAdd W (cs "R"))
    when (m.subdir = cs "cur") (mbAdd W (cs "O"))
    when (84 ∈ f) (mbAdd W (cs "D"))
    when (70 ∈ f) (mbAdd W (cs "F"))
    when (82 ∈ f) (mbAdd W (cs "A"))
    let c ← low (W.gmtime (some d))
    setFrom W (cs "MAILER-DAEMON") (.at_ c)
  | .mh => do
    let f := mdFlags m
    when (83 ∉ f) (addSeq (item "unseen"))
    when (82 ∈ f) (addSeq (item "replied"))
    when (70 ∈ f) (addSeq (item "flagged"))
  | .babyl => do
    let f := mdFlags m
    when (83 ∉ f) (addLabel (item "unseen"))
    when (84 ∈ f) (addLabel (item "deleted"))
    when (82 ∈ f) (addLabel (item "answered"))
    when (80 ∈ f) (addLabel (item "forwarded"))
  | .plain => return ()
/-- `del message['status']`, `del message['x-status']` -/
def dropStatus : MM U D R Unit := set_ fun s => { s with base := delB W (delB W s.base (cs "status")) (cs "x-status") }
/-- `' '.join(self.get_from().split()[-5:])` -/
def lastFive (m : Msg D R) : T := let l := W.words m.from_; (l.drop (l.length - 5)).intersperse [32] |>.flatten
/-- :1779-1825 -/
def fromMbox (m : Msg D R) : Kind → MM U D R Unit
  | .maildir => do
    let f ← lift (mbFlags W m)
    when (79 ∈ f) (setSubdir (cs "cur"))
    when (70 ∈ f) (mdAdd (cs "F"))
    when (65 ∈ f) (mdAdd (cs "R"))
    when (82 ∈ f) (mdAdd (cs "S"))
    when (68 ∈ f) (mdAdd (cs "T"))
    dropStatus W
    catch_ (fun e => W.isA "ValueError" e || W.isA "OverflowError" e) (do let c ← low (W.strptime (lastFive W m) (cs "%a %b %d %H:%M:%S %Y")); setDate W (← low (W.timegm c))) fun _ => return ()
  | .mbox => do mbSet W (← lift (mbFlags W m)); setFrom W m.from_ .none_
  | .mh => do
    let f ← lift (mbFlags W m)
    when (82 ∉ f) (addSeq (item "unseen"))
    when (65 ∈ f) (addSeq (item "replied"))
    when (70 ∈ f) (addSeq (item "flagged"))
    dropStatus W
  | .babyl => do
    let f ← lift (mbFlags W m)
    when (82 ∉ f) (addLabel (item "unseen"))
    when (68 ∈ f) (addLabel (item "deleted"))
    when (65 ∈ f) (addLabel (item "answered"))
    dropStatus W
  | .plain => return ()
/-- :1868-1901 -/
def fromMh (m : Msg D R) : Kind → MM U D R Unit
  | .maildir => do
    setSubdir (cs "cur")
    when (item "unseen" ∉ m.seqs) (mdAdd (cs "S"))
    when (item "flagged" ∈ m.seqs) (mdAdd (cs "F"))
    when (item "replied" ∈ m.seqs) (mdAdd (cs "R"))
  | .mbox => do
    mbAdd W (if item "unseen" ∉ m.seqs then cs "RO" else cs "O")
    when (item "flagged" ∈ m.seqs) (mbAdd W (cs "F"))
    when (item "replied" ∈ m.seqs) (mbAdd W (cs "A"))
  | .mh => eachM addSeq m.seqs
  | .babyl => do
    when (item "unseen" ∈ m.seqs) (addLabel (item "unseen"))
    when (item "replied" ∈ m.seqs) (addLabel (item "answered"))
  | .plain => return ()
/-- :1960-1996 -/
def fromBabyl (m : Msg D R) : Kind → MM U D R Unit
  | .maildir => do
    setSubdir (cs "cur")
    when (item "unseen" ∉ m.labels) (mdAdd (cs "S"))
    when (item "forwarded" ∈ m.labels ∨ item "resent" ∈ m.labels) (mdAdd (cs "P"))
    when (item "answered" ∈ m.labels) (mdAdd (cs "R"))
    when (item "deleted" ∈ m.labels) (mdAdd (cs "T"))
  | .mbox => do
    mbAdd W (if item "unseen" ∉ m.labels then cs "RO" else cs "O")
    when (item "deleted" ∈ m.labels) (mbAdd W (cs "D"))
    when (item "answered" ∈ m.labels) (mbAdd W (cs "A"))
  | .mh => do
    when (item "unseen" ∈ m.labels) (addSeq (item "unseen"))
    when (item "answered" ∈ m.labels) (addSeq (item "replied"))
  | .babyl => do
    -- `message.set_visible(self.get_visible())`: two calls of `Message` on a plain message; `told_visible` (ToSpec.lean) proves that this is what they do
    set_ fun s => { s with visible := m.visible }
    eachM addLabel m.labels
  | .plain => return ()
/-- `m._explain_to(message)`; for what is no `Message`, the text of its type -/
def explain (m : Msg D R) (other : Option T) : MM U D R Unit := do
  match other with
  | some ty => raise (.typeError (Zf.str (if m.kind = .plain then cs "Cannot convert to specified type" else cs "Cannot convert to specified type: " ++ ty)))
  | none =>
    let s ← self_
    match m.kind with
    | .plain => return ()
    | .maildir => match m.date with | some d => fromMaildir W m d s.kind | none => raise .modelFuel
    | .mbox => fromMbox W m s.kind
    | .mh => fromMh W m s.kind
    | .babyl => fromBabyl W m s.kind
/-- `_become_message`, :1594-1599: the attributes of every message, and none of the class of the other one -/
def become (b : Base R) : MM U D R Unit := set_ fun s => { s with base := b }
/-- `Message.__init__`, :1575-1592. That None has no `read` is known, so the order of the last two tests does not show. -/
def fill (x : Src D R) : MM U D R Unit := match x with
  | .email b => become b
  | .msg m => do become m.base; explain W m none
  | .bytes b => do become (← low (W.fromBytes b))
  | .str t => do become (← low (W.fromString t))
  | .text f => do become (← low (W.fromFile f))
  | .none_ => become W.fresh
  | .obj n ty => do
    if (← low (W.hasRead n)) = true then become (← low (W.fromBinary n))
    else raise (.typeError (Zf.str (cs "Invalid message type: " ++ ty)))
def unixOf : Src D R → Option T | .email b => b.unixfrom | .msg m => m.base.unixfrom | _ => none
def blank (k : Kind) : Msg D R := { kind := k, base := W.fresh, subdir := cs "new", info := [], date := none, from_ := [], seqs := [], labels := [], visible := W.fresh }
/-- What `__init__` of each class does before that of `Message`, :1614-1619, 1723-1730, 1840-1843, 1912-1916 -/
def begin_ (k : Kind) (x : Src D R) : MM U D R Unit := match k with
  | .maildir => do let d ← low W.now; set_ fun s => { s with date := some d }
  | .mbox => do
    setFrom W (cs "MAILER-DAEMON") .now
    match unixOf x with
    | some t => if (cs "From ").isPrefixOf t = true then setFrom W (t.drop 5) .none_ else return ()
    | none => return ()
  | _ => return ()
def make (k : Kind) (x : Src D R) : M U (Msg D R) := fun u =>
  match (do begin_ W k x; fill W x : MM U D R Unit) (blank W k, u) with
  | (.ok _, s) => (.ok s.1, s.2)
  | (.error e, s) => (.error e, s.2)
end
end PyLean.TextLibs.Mb
