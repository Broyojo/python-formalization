import PyLean.TextLibs.Mb.FileSpec

/-!
The class Mailbox of Lib/mailbox.py:34-271, CPython 3.15.2: what its methods do with the methods that a subclass gives, and `_dump_message`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-- The methods of `self` that a body calls, which a subclass may have given, and what is outside. Files, iterators, factories, messages of email and other objects are numbers. -/
structure BoxW (U K V : Type) where
  isA : String → PyExc → Bool
  expanduser : T → M U T
  abspath : T → M U T
  lock : M U Unit
  close : M U Unit
  remove : K → M U Unit
  discard : K → M U Unit
  setitem : K → V → M U Unit
  getitem : K → M U V
  getMessage : K → M U V
  getBytes : K → M U B
  getFile : K → M U Nat
  /-- `pop(key)` -/
  pop : K → M U V
  keys : M U (List K)
  iterkeys : M U Nat
  itervalues : M U Nat
  iteritems : M U Nat
  /-- `next` of an iterator of keys, of values, of pairs; none at the end -/
  nextKey : Nat → M U (Option K)
  nextVal : Nat → M U (Option V)
  nextPair : Nat → M U (Option (K × V))
  /-- `bool(factory)`, `factory(file)`, `file.close()` -/
  truth : Nat → M U Bool
  build : Nat → Nat → M U V
  closeF : Nat → M U Unit
  /-- `email.message_from_bytes`, `as_string` -/
  parse : B → M U Nat
  asString : Nat → M U T
  /-- `hasattr(arg, name)`, `arg.name()`, `iter(arg)` -/
  has : Nat → T → M U Bool
  ask : Nat → T → M U Nat
  iter : Nat → M U Nat
  /-- `BytesGenerator(buffer, mangle, 0).flatten(message)`: what is in the buffer -/
  flatten : Nat → Bool → M U B
  warn : T → M U Unit
  getvalue : Nat → M U T
  readline : Nat → M U B
  write : B → M U Unit
  linesep : B
  /-- `_append_newline` -/
  append : Bool

/-- What `_dump_message` is given -/
inductive Src2 | email (n : Nat) | str (t : T) | bytes (b : B) | sio (n : Nat) | file (n : Nat) | other (ty : T) deriving DecidableEq
def keyErr (t : String) : PyExc := .named "KeyError" (Zf.str (UnicodeObj.unicodeRepr (cs t)))

section
variable {U K V : Type} (W : BoxW U K V)
def boxInit (path : T) (factory : Option Nat) : M U (T × Option Nat) := do return (← W.abspath (← W.expanduser path), factory)
/-- `me` is the mailbox itself by its identity, a number; 0 is None. -/
def boxEnter (me : Nat) : M U Nat := do W.lock; return me
def boxExit : M U Unit := do W.close; return ()
def delitem (k : K) : M U Unit := W.remove k
def discard (k : K) : M U Unit := catch_ (W.isA "KeyError") (W.remove k) fun _ => return ()
def get (k : K) (d : V) : M U V := catch_ (W.isA "KeyError") (W.getitem k) fun _ => return d
def getitem (factory : Option Nat) (k : K) : M U V := do
  let t ← (match factory with | none => return false | some f => W.truth f)
  match t, factory with
  | true, some f => do let x ← W.getFile k; finallyX (W.build f x) (W.closeF x)
  | _, _ => W.getMessage k
def getString (k : K) : M U T := do W.asString (← W.parse (← W.getBytes k))
def collect {α : Type} (next : M U (Option α)) : Nat → List α → M U (List α)
  | 0, _ => raise .modelFuel
  | n + 1, acc => do match ← next with | none => return acc | some a => collect next n (acc ++ [a])
def keys (n : Nat) : M U (List K) := do let i ← W.iterkeys; collect (W.nextKey i) n []
def values (n : Nat) : M U (List V) := do let i ← W.itervalues; collect (W.nextVal i) n []
def items (n : Nat) : M U (List (K × V)) := do let i ← W.iteritems; collect (W.nextPair i) n []
/-- To the next key with a message -/
def skip (i : Nat) : Nat → M U (Option (K × V))
  | 0 => raise .modelFuel
  | n + 1 => do match ← W.nextKey i with
    | none => return none
    | some k => match ← catch_ (W.isA "KeyError") (do return some (← W.getitem k)) (fun _ => return none) with
      | some v => return some (k, v)
      | none => skip i n
/-- One step of the generators; `g` is the iterator of keys, none before the first step. -/
def stepItems (n : Nat) (g : Option Nat) : M U (Option (K × V) × Nat) := do
  let i ← (match g with | none => W.iterkeys | some i => return i)
  return (← skip W i n, i)
def stepValues (n : Nat) (g : Option Nat) : M U (Option V × Nat) := do let r ← stepItems W n g; return (r.1.map (·.2), r.2)
def boxIter : M U Nat := W.itervalues
def each (f : K → M U Unit) : List K → M U Unit | [] => return () | k :: l => do f k; each f l
def clear : M U Unit := do each W.discard (← W.keys)
def pop (k : K) (d : V) : M U V := do
  match ← catch_ (W.isA "KeyError") (do return some (← W.getitem k)) (fun _ => return none) with
  | none => return d
  | some v => do W.discard k; return v
def popitem : M U (K × V) := do
  let i ← W.iterkeys
  match ← W.nextKey i with
  | some k => return (k, ← W.pop k)
  | none => raise (keyErr "No messages in mailbox")
def putAll (i : Nat) : Nat → Bool → M U Bool
  | 0, _ => raise .modelFuel
  | n + 1, bad => do match ← W.nextPair i with
    | none => return bad
    | some (k, v) => do let b ← catch_ (W.isA "KeyError") (do W.setitem k v; return bad) (fun _ => return true); putAll i n b
def update (n : Nat) (arg : Nat) : M U Unit := do
  let source ← (do if (← W.has arg (cs "iteritems")) = true then W.ask arg (cs "iteritems") else if (← W.has arg (cs "items")) = true then W.ask arg (cs "items") else return arg)
  let bad ← putAll W (← W.iter source) n false
  if bad = true then raise (keyErr "No message with key(s)")
/-- `_string_to_bytes`; a str is ASCII if all its code points are below 128. -/
def toBytes (t : T) : Py B := if t.all (· < 128) = true then .ok t else .error (.valueError "String input must be ASCII-only; use bytes or a Message instead")
/-- `data.replace(b'\n', linesep)` -/
def nl (ls b : B) : B := b.flatMap fun c => if c = 10 then ls else [c]
def ends (s b : B) : Bool := s.isSuffixOf b
/-- `message.replace(b'\nFrom ', b'\n>From ')` -/
def mangle : B → B
  | [] => []
  | c :: r => if c = 10 ∧ (cs "From ").isPrefixOf r = true then 10 :: 62 :: mangle r else c :: mangle r
def lf (l : B) : B := if ends [13, 10] l = true then l.take (l.length - 2) ++ [10] else if ends [13] l = true then l.take (l.length - 1) ++ [10] else l
def whole (b : B) : M U Unit := do W.write b; if W.append = true ∧ ends W.linesep b = false then W.write W.linesep
def dumpLines (mg : Bool) (f : Nat) : Nat → Option B → M U (Option B)
  | 0, _ => raise .modelFuel
  | n + 1, last => do
    let l := lf (← W.readline f)
    if l = [] then return last
    let l := if mg = true ∧ (cs "From ").isPrefixOf l = true then cs ">From " ++ l.drop 5 else l
    let l := nl W.linesep l
    W.write l
    dumpLines mg f n (some l)
def dump (n : Nat) (m : Src2) (mg : Bool) : M U Unit :=
  let bytes := fun b => whole W (nl W.linesep (if mg = true then mangle b else b))
  match m with
  | .email x => do whole W (nl W.linesep (← W.flatten x mg))
  | .str t => do bytes (← lift (toBytes t))
  | .bytes b => bytes b
  | .sio x => do W.warn (cs "Use of StringIO input is deprecated, use BytesIO instead"); bytes (← lift (toBytes (← W.getvalue x)))
  | .file f => do
    let f ← (do if (← W.has f (cs "buffer")) = true then do W.warn (cs "Use of text mode files is deprecated, use a binary mode file instead"); W.ask f (cs "buffer") else return f)
    match ← dumpLines W mg f n none with
    | some l => if W.append = true ∧ l ≠ [] ∧ ends W.linesep l = false then W.write W.linesep
    | none => return ()
  | .other ty => raise (.typeError (Zf.str (cs "Invalid message type: " ++ ty)))
end

/-! ### Statements -/

section
variable {U K V : Type} {W : BoxW U K V} {h : PyExc → U → Prop} {u : U}
/-- `m`, and for a KeyError `other` in its place -/
def Unless {α : Type} (W : BoxW U K V) (m : M U α) (h : PyExc → U → Prop) (u : U) (k : α → U → Prop) (other : U → Prop) : Prop := Tries (m u) k fun e u => if W.isA "KeyError" e = true then other u else h e u
/-- Without a factory, or with one that is false: `get_message`. Else the factory gets the file, which is closed after it, also after an exception; one of the closing takes the place of that. -/
def GetitemIs (W : BoxW U K V) (a : Option Nat × K) (h : PyExc → U → Prop) (u : U) (k : V → U → Prop) : Prop :=
  match a.1 with
  | none => Go h (W.getMessage a.2) u k
  | some f => Go h (W.truth f) u fun t u => if t = false then Go h (W.getMessage a.2) u k else
      Go h (W.getFile a.2) u fun x u => Tries (W.build f x u) (fun v u => Go h (W.closeF x) u fun _ u => k v u) fun e u => Go h (W.closeF x) u fun _ u => h e u
/-- `next` until the end; `acc` are the items so far. -/
def AllIs {α : Type} (next : M U (Option α)) (h : PyExc → U → Prop) (k : List α → U → Prop) : Nat → List α → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, acc, u => Go h next u fun x u => match x with | none => k acc u | some a => AllIs next h k n (acc ++ [a]) u
/-- Keys whose message is gone (a KeyError) are left out. -/
def SkipIs (W : BoxW U K V) (i : Nat) (h : PyExc → U → Prop) (k : Option (K × V) → U → Prop) : Nat → U → Prop
  | 0, u => h .modelFuel u
  | n + 1, u => Go h (W.nextKey i) u fun x u => match x with | none => k none u | some a => Unless W (W.getitem a) h u (fun v u => k (some (a, v)) u) (SkipIs W i h k n)
def StepIs (W : BoxW U K V) (a : Nat × Option Nat) (h : PyExc → U → Prop) (u : U) (k : Option (K × V) × Nat → U → Prop) : Prop :=
  let go := fun i u => SkipIs W i h (fun x u => k (x, i) u) a.1 u
  match a.2 with | none => Go h W.iterkeys u go | some i => go i u
/-- One after the other; the first exception ends it. -/
def EachIs (f : K → M U Unit) (h : PyExc → U → Prop) (k : Unit → U → Prop) : List K → U → Prop | [], u => k () u | a :: l, u => Go h (f a) u fun _ u => EachIs f h k l u
/-- `__setitem__` for each pair; `bad` is whether one was a KeyError. -/
def PutIs (W : BoxW U K V) (i : Nat) (h : PyExc → U → Prop) (k : Bool → U → Prop) : Nat → Bool → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, bad, u => Go h (W.nextPair i) u fun x u => match x with | none => k bad u | some a => Unless W (W.setitem a.1 a.2) h u (fun _ u => PutIs W i h k n bad u) (PutIs W i h k n true)
/-- The items of `iteritems()` if there is that, else of `items()`, else of the argument; all are tried, and only then a KeyError says that there was one. -/
def UpdateIs (W : BoxW U K V) (a : Nat × Nat) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let go := fun s u => Go h (W.iter s) u fun i u => PutIs W i h (fun bad u => if bad = true then h (keyErr "No message with key(s)") u else k () u) a.1 false u
  Go h (W.has a.2 (cs "iteritems")) u fun b u => if b = true then Go h (W.ask a.2 (cs "iteritems")) u go else Go h (W.has a.2 (cs "items")) u fun b u => if b = true then Go h (W.ask a.2 (cs "items")) u go else go a.2 u
/-- The bytes, and a line end behind them if the mailbox wants one and there is none -/
def WholeIs (W : BoxW U K V) (b : B) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := Go h (W.write b) u fun _ u => if W.append = true ∧ ends W.linesep b = false then Go h (W.write W.linesep) u k else k () u
/-- Line by line: CR LF and CR at the end of a line are LF; an empty line is the end; with `mg` "From " at the start of a line gets a ">"; LF is written as the line end. `last` is the last that was written. -/
def LinesOf (W : BoxW U K V) (mg : Bool) (f : Nat) (h : PyExc → U → Prop) (k : Option B → U → Prop) : Nat → Option B → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, last, u => Go h (W.readline f) u fun l u => if lf l = [] then k last u else
      let w := nl W.linesep (if mg = true ∧ (cs "From ").isPrefixOf (lf l) = true then 62 :: lf l else lf l)
      Go h (W.write w) u fun _ u => LinesOf W mg f h k n (some w) u
def DumpIs (W : BoxW U K V) (a : Nat × Src2 × Bool) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let bytes := fun b u => WholeIs W (nl W.linesep (if a.2.2 = true then mangle b else b)) h u k
  let str := fun (t : T) u => if ∀ c ∈ t, c < 128 then bytes t u else h (.valueError "String input must be ASCII-only; use bytes or a Message instead") u
  let file := fun f u => LinesOf W a.2.2 f h (fun last u => if W.append = true ∧ ∃ l, last = some l ∧ l ≠ [] ∧ ends W.linesep l = false then Go h (W.write W.linesep) u k else k () u) a.1 none u
  match a.2.1 with
  | .email x => Go h (W.flatten x a.2.2) u fun b u => WholeIs W (nl W.linesep b) h u k
  | .str t => str t u
  | .bytes b => bytes b u
  | .sio x => Go h (W.warn (cs "Use of StringIO input is deprecated, use BytesIO instead")) u fun _ u => Go h (W.getvalue x) u str
  | .file f => Go h (W.has f (cs "buffer")) u fun b u => if b = true then Go h (W.warn (cs "Use of text mode files is deprecated, use a binary mode file instead")) u fun _ u => Go h (W.ask f (cs "buffer")) u file else file f u
  | .other ty => h (.typeError (Zf.str (cs "Invalid message type: " ++ ty))) u

theorem goC {α : Type} {m : M U α} {k k' : α → U → Prop} (H : ∀ a u, k a u ↔ k' a u) : Tries (m u) k h ↔ Go h m u k' := tries_congr H fun _ _ => Iff.rfl
theorem getitem_iff {a : Option Nat × K} {k : V → U → Prop} : Tries (getitem W a.1 a.2 u) k h ↔ GetitemIs W a h u k := by
  obtain ⟨f, x⟩ := a; unfold getitem GetitemIs; cases f with
  | none => rw [tries_bind, tries_pure]
  | some f =>
    dsimp only; rw [tries_bind]; refine goC fun t u => ?_; cases t with
    | false => exact Iff.rfl
    | true => simp only [Bool.true_eq_false, ite_false]; rw [tries_bind]; refine goC fun x u => ?_; exact tries_finally
theorem all_iff2 {α : Type} {next : M U (Option α)} {k : List α → U → Prop} : ∀ {n acc u}, Tries (collect next n acc u) k h ↔ AllIs next h k n acc u
  | 0, _, _ => tries_raise
  | n + 1, acc, u => by unfold collect AllIs; rw [tries_bind]; refine goC fun x u => ?_; cases x with | none => exact tries_pure | some a => exact all_iff2
theorem opt_iff {α β : Type} {m : M U α} {f : Option α → M U β} {k : β → U → Prop} :
    Tries ((catch_ (W.isA "KeyError") (do return some (← m)) (fun _ => return none) >>= f) u) k h ↔ Unless W m h u (fun v u => Tries (f (some v) u) k h) fun u => Tries (f none u) k h := by
  rw [tries_bind, tries_catch, tries_bind]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => ite_iff tries_pure Iff.rfl
theorem skip_iff {i : Nat} {k : Option (K × V) → U → Prop} : ∀ {n u}, Tries (skip W i n u) k h ↔ SkipIs W i h k n u
  | 0, _ => tries_raise
  | n + 1, u => by
    unfold skip SkipIs; rw [tries_bind]; refine goC fun x u => ?_; cases x with
    | none => exact tries_pure
    | some a => dsimp only; rw [opt_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => ite_iff skip_iff Iff.rfl
theorem step_iff {a : Nat × Option Nat} {k : Option (K × V) × Nat → U → Prop} : Tries (stepItems W a.1 a.2 u) k h ↔ StepIs W a h u k := by
  have g : ∀ i u, Tries ((do return (← skip W i a.1, i) : M U _) u) k h ↔ SkipIs W i h (fun x u => k (x, i) u) a.1 u := fun i u => by rw [tries_bind, ← skip_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
  unfold stepItems StepIs; rw [tries_bind]; cases a.2 with
  | none => exact goC g
  | some i => exact tries_pure.trans (g i u)
theorem each_iff {f : K → M U Unit} {k : Unit → U → Prop} : ∀ {l u}, Tries (each f l u) k h ↔ EachIs f h k l u
  | [], _ => tries_pure
  | a :: l, u => by unfold each EachIs; rw [tries_bind]; exact goC fun _ _ => each_iff
theorem put_iff {i : Nat} {k : Bool → U → Prop} : ∀ {n b u}, Tries (putAll W i n b u) k h ↔ PutIs W i h k n b u
  | 0, _, _ => tries_raise
  | n + 1, b, u => by
    unfold putAll PutIs; rw [tries_bind]; refine goC fun x u => ?_; cases x with
    | none => exact tries_pure
    | some a => dsimp only; rw [tries_bind, tries_catch, tries_bind]; exact tries_congr (fun _ _ => tries_pure.trans put_iff) fun _ _ => ite_iff (tries_pure.trans put_iff) Iff.rfl
theorem update_iff {a : Nat × Nat} {k : Unit → U → Prop} : Tries (update W a.1 a.2 u) k h ↔ UpdateIs W a h u k := by
  have g : ∀ s u, Tries ((do let bad ← putAll W (← W.iter s) a.1 false; if bad = true then raise (keyErr "No message with key(s)") else return () : M U Unit) u) k h ↔ Go h (W.iter s) u fun i u => PutIs W i h (fun bad u => if bad = true then h (keyErr "No message with key(s)") u else k () u) a.1 false u := fun s u => by
    rw [tries_bind]; refine goC fun i u => ?_; rw [tries_bind, put_iff]
    have e : (fun (bad : Bool) u => Tries ((if bad = true then raise (keyErr "No message with key(s)") else return () : M U Unit) u) k h) = fun bad u => if bad = true then h (keyErr "No message with key(s)") u else k () u := by
      funext b u; exact propext (tries_ite.trans (ite_iff tries_raise tries_pure))
    exact iff_of_eq (congrArg (fun z => PutIs W i h z a.1 false u) e)
  unfold update UpdateIs; rw [tries_bind, tries_bind]; refine goC fun b u => ?_; rw [tries_ite]; refine ite_iff (goC g) ?_
  rw [tries_bind]; refine goC fun b u => ?_; rw [tries_ite]; exact ite_iff (goC g) (tries_pure.trans (g _ _))
theorem whole_iff {b : B} {k : Unit → U → Prop} : Tries (whole W b u) k h ↔ WholeIs W b h u k := by
  unfold whole WholeIs; rw [tries_bind]; refine goC fun _ u => ?_; rw [tries_ite]; exact ite_iff Iff.rfl tries_pure
theorem lines_of_iff {mg : Bool} {f : Nat} {k : Option B → U → Prop} : ∀ {n last u}, Tries (dumpLines W mg f n last u) k h ↔ LinesOf W mg f h k n last u
  | 0, _, _ => tries_raise
  | n + 1, last, u => by
    unfold dumpLines LinesOf; rw [tries_bind]; refine goC fun l u => ?_; dsimp only; rw [tries_ite]; refine ite_iff tries_pure ?_
    have e : (if mg = true ∧ (cs "From ").isPrefixOf (lf l) = true then cs ">From " ++ (lf l).drop 5 else lf l) = if mg = true ∧ (cs "From ").isPrefixOf (lf l) = true then 62 :: lf l else lf l := by
      split
      · rename_i c; obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 c.2; rw [← ht]; rfl
      · rfl
    rw [e, tries_bind]; exact goC fun _ _ => lines_of_iff
theorem str_iff {t : T} {f : B → M U Unit} {k : Unit → U → Prop} : Tries ((do f (← lift (toBytes t)) : M U Unit) u) k h ↔ if ∀ c ∈ t, c < 128 then Tries (f t u) k h else h (.valueError "String input must be ASCII-only; use bytes or a Message instead") u := by
  rw [tries_bind, tries_lift]; unfold toBytes; by_cases c : ∀ c ∈ t, c < 128
  · rw [ite_eq_left c, ite_eq_left (by simpa using c)]; exact Iff.rfl
  · rw [ite_eq_right c, ite_eq_right (by simpa using c)]; exact Iff.rfl
theorem dump_iff {a : Nat × Src2 × Bool} {k : Unit → U → Prop} : Tries (dump W a.1 a.2.1 a.2.2 u) k h ↔ DumpIs W a h u k := by
  obtain ⟨n, m, mg⟩ := a; unfold dump DumpIs; cases m with
  | email x => dsimp only; rw [tries_bind]; exact goC fun _ _ => whole_iff
  | bytes b => exact whole_iff
  | str t => exact str_iff.trans (ite_iff whole_iff Iff.rfl)
  | sio x => dsimp only; rw [tries_bind]; refine goC fun _ u => ?_; rw [tries_bind]; exact goC fun _ u => str_iff.trans (ite_iff whole_iff Iff.rfl)
  | other ty => exact tries_raise
  | file f =>
    dsimp only
    have g : ∀ f u, Tries ((do match ← dumpLines W mg f n none with | some l => (if W.append = true ∧ l ≠ [] ∧ ends W.linesep l = false then W.write W.linesep else return ()) | none => return () : M U Unit) u) k h ↔
        LinesOf W mg f h (fun last u => if W.append = true ∧ ∃ l, last = some l ∧ l ≠ [] ∧ ends W.linesep l = false then Go h (W.write W.linesep) u k else k () u) n none u := fun f u => by
      rw [tries_bind, lines_of_iff]
      refine iff_of_eq (congrArg (fun z => LinesOf W mg f h z n none u) (funext fun last => funext fun u => propext ?_))
      cases last with
      | none => simp only [reduceCtorEq, false_and, exists_false, and_false, ite_false]; exact tries_pure
      | some l => simp only [Option.some.injEq, exists_eq_left']; rw [tries_ite]; exact ite_iff Iff.rfl tries_pure
    rw [tries_bind, tries_bind]; refine goC fun b u => ?_; rw [tries_ite]; refine ite_iff ?_ (tries_pure.trans (g _ _))
    rw [tries_bind]; refine goC fun _ u => ?_; exact goC g
end

/-- The functions of the class -/
structure Fns where
  init : ∀ {U K V : Type}, BoxW U K V → T × Option Nat → M U (T × Option Nat) := fun W a => boxInit W a.1 a.2
  enter : ∀ {U K V : Type}, BoxW U K V → Nat → M U Nat := fun W => boxEnter W
  exit : ∀ {U K V : Type}, BoxW U K V → Unit → M U Unit := fun W _ => boxExit W
  delitem : ∀ {U K V : Type}, BoxW U K V → K → M U Unit := fun W => Mb.delitem W
  discard : ∀ {U K V : Type}, BoxW U K V → K → M U Unit := fun W => Mb.discard W
  get : ∀ {U K V : Type}, BoxW U K V → K × V → M U V := fun W a => Mb.get W a.1 a.2
  getitem : ∀ {U K V : Type}, BoxW U K V → Option Nat × K → M U V := fun W a => Mb.getitem W a.1 a.2
  getString : ∀ {U K V : Type}, BoxW U K V → K → M U T := fun W => Mb.getString W
  keys : ∀ {U K V : Type}, BoxW U K V → Nat → M U (List K) := fun W => Mb.keys W
  values : ∀ {U K V : Type}, BoxW U K V → Nat → M U (List V) := fun W => Mb.values W
  items : ∀ {U K V : Type}, BoxW U K V → Nat → M U (List (K × V)) := fun W => Mb.items W
  stepItems : ∀ {U K V : Type}, BoxW U K V → Nat × Option Nat → M U (Option (K × V) × Nat) := fun W a => Mb.stepItems W a.1 a.2
  stepValues : ∀ {U K V : Type}, BoxW U K V → Nat × Option Nat → M U (Option V × Nat) := fun W a => Mb.stepValues W a.1 a.2
  iter : ∀ {U K V : Type}, BoxW U K V → Unit → M U Nat := fun W _ => boxIter W
  clear : ∀ {U K V : Type}, BoxW U K V → Unit → M U Unit := fun W _ => Mb.clear W
  pop : ∀ {U K V : Type}, BoxW U K V → K × V → M U V := fun W a => Mb.pop W a.1 a.2
  popitem : ∀ {U K V : Type}, BoxW U K V → Unit → M U (K × V) := fun W _ => Mb.popitem W
  update : ∀ {U K V : Type}, BoxW U K V → Nat × Nat → M U Unit := fun W a => Mb.update W a.1 a.2
  toBytes : T → Py B := Mb.toBytes
  dump : ∀ {U K V : Type}, BoxW U K V → Nat × Src2 × Bool → M U Unit := fun W a => Mb.dump W a.1 a.2.1 a.2.2
/-- `g` has just the outcomes of `Steps`, for all methods of the subclass and all that is outside. -/
def BoxOnly {A α : Type → Type → Type} (Steps : ∀ {U K V : Type}, BoxW U K V → A K V → (PyExc → U → Prop) → U → (α K V → U → Prop) → Prop) (g : ∀ {U K V : Type}, BoxW U K V → A K V → M U (α K V)) : Prop :=
  ∀ (U K V : Type) (W : BoxW U K V), Only (fun a u R => Steps W a (Err R) u (Ret R)) (g W)
structure BoxSpec (F : Fns) : Prop where
  /-- `os.path.abspath(os.path.expanduser(path))` and the factory; `create` is not looked at -/
  init : BoxOnly (A := fun _ _ => T × Option Nat) (α := fun _ _ => T × Option Nat) (fun W a h u k => Go h (W.expanduser a.1) u fun p u => Go h (W.abspath p) u fun p u => k (p, a.2) u) F.init
  /-- `lock()`; then the answer is the mailbox `me` itself -/
  enter : BoxOnly (A := fun _ _ => Nat) (α := fun _ _ => Nat) (fun W me h u k => Go h W.lock u fun _ u => k me u) F.enter
  /-- `close()`; the answer is None, so an exception goes on -/
  exit : BoxOnly (A := fun _ _ => Unit) (α := fun _ _ => Unit) (fun W _ h u k => Go h W.close u k) F.exit
  delitem : BoxOnly (A := fun K _ => K) (α := fun _ _ => Unit) (fun W a h u k => Go h (W.remove a) u k) F.delitem
  discard : BoxOnly (A := fun K _ => K) (α := fun _ _ => Unit) (fun W a h u k => Unless W (W.remove a) h u k (k ())) F.discard
  get : BoxOnly (A := fun K V => K × V) (α := fun _ V => V) (fun W a h u k => Unless W (W.getitem a.1) h u k (k a.2)) F.get
  getitem : BoxOnly (A := fun K _ => Option Nat × K) (α := fun _ V => V) (fun W => GetitemIs W) F.getitem
  getString : BoxOnly (A := fun K _ => K) (α := fun _ _ => T) (fun W a h u k => Go h (W.getBytes a) u fun b u => Go h (W.parse b) u fun m u => Go h (W.asString m) u k) F.getString
  keys : BoxOnly (A := fun _ _ => Nat) (α := fun K _ => List K) (fun W n h u k => Go h W.iterkeys u fun i u => AllIs (W.nextKey i) h k n [] u) F.keys
  values : BoxOnly (A := fun _ _ => Nat) (α := fun _ V => List V) (fun W n h u k => Go h W.itervalues u fun i u => AllIs (W.nextVal i) h k n [] u) F.values
  items : BoxOnly (A := fun _ _ => Nat) (α := fun K V => List (K × V)) (fun W n h u k => Go h W.iteritems u fun i u => AllIs (W.nextPair i) h k n [] u) F.items
  stepItems : BoxOnly (A := fun _ _ => Nat × Option Nat) (α := fun K V => Option (K × V) × Nat) (fun W => StepIs W) F.stepItems
  stepValues : BoxOnly (A := fun _ _ => Nat × Option Nat) (α := fun _ V => Option V × Nat) (fun W a h u k => StepIs W a h u fun r u => k (r.1.map (·.2), r.2) u) F.stepValues
  iter : BoxOnly (A := fun _ _ => Unit) (α := fun _ _ => Nat) (fun W _ h u k => Go h W.itervalues u k) F.iter
  clear : BoxOnly (A := fun _ _ => Unit) (α := fun _ _ => Unit) (fun W _ h u k => Go h W.keys u fun l u => EachIs W.discard h k l u) F.clear
  /-- Only a KeyError of the reading gives the default; one of `discard` goes on. -/
  pop : BoxOnly (A := fun K V => K × V) (α := fun _ V => V) (fun W a h u k => Unless W (W.getitem a.1) h u (fun v u => Go h (W.discard a.1) u fun _ u => k v u) (k a.2)) F.pop
  popitem : BoxOnly (A := fun _ _ => Unit) (α := fun K V => K × V) (fun W _ h u k => Go h W.iterkeys u fun i u => Go h (W.nextKey i) u fun x u => match x with | none => h (keyErr "No messages in mailbox") u | some a => Go h (W.pop a) u fun v u => k (a, v) u) F.popitem
  update : BoxOnly (A := fun _ _ => Nat × Nat) (α := fun _ _ => Unit) (fun W => UpdateIs W) F.update
  toBytes : ∀ t, F.toBytes t = if ∀ c ∈ t, c < 128 then .ok t else .error (.valueError "String input must be ASCII-only; use bytes or a Message instead")
  dump : BoxOnly (A := fun _ _ => Nat × Src2 × Bool) (α := fun _ _ => Unit) (fun W => DumpIs W) F.dump
theorem box_spec : BoxSpec {} where
  init := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold boxInit; rw [tries_bind]; refine goC fun _ _ => ?_; rw [tries_bind]; exact goC fun _ _ => tries_pure
  enter := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold boxEnter; rw [tries_bind]; exact goC fun _ _ => tries_pure
  exit := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold boxExit; rw [tries_bind]; exact goC fun _ _ => tries_pure
  delitem := by intro _ _ _ _ _ _ _; rw [run_iff]; exact Iff.rfl
  discard := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.discard; rw [tries_catch]; exact tries_congr (fun _ _ => Iff.rfl) fun _ _ => ite_iff tries_pure Iff.rfl
  get := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.get; rw [tries_catch]; exact tries_congr (fun _ _ => Iff.rfl) fun _ _ => ite_iff tries_pure Iff.rfl
  getitem := by intro _ _ _ _ _ _ _; rw [run_iff]; exact getitem_iff.symm
  getString := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.getString; rw [tries_bind]; refine goC fun _ _ => ?_; rw [tries_bind]
  keys := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.keys; rw [tries_bind]; exact goC fun _ _ => all_iff2
  values := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.values; rw [tries_bind]; exact goC fun _ _ => all_iff2
  items := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.items; rw [tries_bind]; exact goC fun _ _ => all_iff2
  stepItems := by intro _ _ _ _ _ _ _; rw [run_iff]; exact step_iff.symm
  stepValues := by intro _ _ _ _ a _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.stepValues; rw [tries_bind]; exact (tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl).trans (step_iff (a := a))
  iter := by intro _ _ _ _ _ _ _; rw [run_iff]; exact Iff.rfl
  clear := by intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.clear; rw [tries_bind]; exact goC fun _ _ => each_iff
  pop := by
    intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.pop; rw [opt_iff]; refine tries_congr (fun _ _ => ?_) fun _ _ => ite_iff tries_pure Iff.rfl
    dsimp only; rw [tries_bind]; exact goC fun _ _ => tries_pure
  popitem := by
    intro _ _ _ _ _ _ _; rw [run_iff]; refine Iff.symm ?_; unfold Mb.popitem; rw [tries_bind]; refine goC fun _ _ => ?_; rw [tries_bind]; refine goC fun x _ => ?_
    cases x with | none => exact tries_raise | some a => dsimp only; rw [tries_bind]; exact goC fun _ _ => tries_pure
  update := by intro _ _ _ _ _ _ _; rw [run_iff]; exact update_iff.symm
  toBytes t := by
    show toBytes t = _; unfold Mb.toBytes; by_cases c : ∀ c ∈ t, c < 128
    · rw [ite_eq_left c, ite_eq_left (by simpa using c)]
    · rw [ite_eq_right c, ite_eq_right (by simpa using c)]
  dump := by intro _ _ _ _ _ _ _; rw [run_iff]; exact dump_iff.symm

/-! ### The methods that a subclass has to give -/

/-- The 13 bodies, each with its arguments as one value of any type -/
structure Abs where
  add : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  remove : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  setitem : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  getMessage : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  getBytes : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  getFile : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  iterkeys : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  contains : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  len : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  flush : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  lock : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  unlock : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
  close : ∀ {U α A : Type}, A → M U α := fun _ => raise (.named "NotImplementedError" "Method must be implemented by subclass")
/-- For any arguments this exception, and nothing changes. -/
def NotImpl (g : ∀ {U α A : Type}, A → M U α) : Prop := ∀ (U α A : Type) (a : A) (u : U), (g a : M U α) u = (.error (.named "NotImplementedError" "Method must be implemented by subclass"), u)
/-- `add`, `remove`, `__setitem__`, `get_message`, `get_bytes`, `get_file`, `iterkeys`, `__contains__`, `__len__`, `flush`, `lock`, `unlock` and `close`, each by itself -/
structure AbstractSpec (F : Abs) : Prop where
  add : NotImpl F.add
  remove : NotImpl F.remove
  setitem : NotImpl F.setitem
  getMessage : NotImpl F.getMessage
  getBytes : NotImpl F.getBytes
  getFile : NotImpl F.getFile
  iterkeys : NotImpl F.iterkeys
  contains : NotImpl F.contains
  len : NotImpl F.len
  flush : NotImpl F.flush
  lock : NotImpl F.lock
  unlock : NotImpl F.unlock
  close : NotImpl F.close
theorem abstract_spec : AbstractSpec {} := by constructor <;> exact fun _ _ _ _ _ => rfl
end PyLean.TextLibs.Mb
