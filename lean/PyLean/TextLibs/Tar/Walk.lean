import PyLean.TextLibs.Tar.Base

/-!
How `TarFile` reads its members: `next`, `_load`, `getmembers`, `getnames`, `_getmember`, `getmember`, `_find_link_target` and `__iter__` (Lib/tarfile.py:2207-2234, 2930-3103).
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- `os.path.normpath` and `os.path.dirname`; `import zlib` -/
structure WalkW (U F : Type) extends FileW U F where
  normpath : T → M U T
  dirname : T → M U T
  zlib : M U Unit

section
variable {U F α : Type} (W : WalkW U F)
/-- The file as `TarInfo.fromtarfile` uses it -/
def rwOf (W : FileW U F) (f : F) : RW U := ⟨W.read f, W.tell f, W.txt, W.intB⟩
def tarOf (s : TF F) : Tar := ⟨s.offset, s.pax, s.encoding, s.errors⟩
def putTar (s : TF F) (t : Tar) : TF F := { s with offset := t.offset, pax := t.pax, encoding := t.encoding, errors := t.errors }
/-- A method of a member that gets the archive -/
def onTar (m : M (Tar × U) α) : AM U F α := fun s => let r := m (tarOf s.1, s.2); (r.1, putTar s.1 r.2.1, r.2.2)
/-- `self.tarinfo.fromtarfile(self)`; `n` bounds the headers and blocks of one member. -/
def readOne (W : FileW U F) (n : Nat) : AM U F (TI Nat) := do onTar (fromtarfile (rwOf W (← self_).fileobj) n (n + 1))
/-- `"%X" % n` -/
def hexU (n : Int) : T := (if n < 0 then [45] else []) ++ (Nat.toDigits 16 n.natAbs).map fun c => c.toUpper.toNat
/-- `self._dbg(2, "0x%X: %s" % (self.offset, e)); self.offset += BLOCKSIZE; continue` -/
def skip (e : PyExc) : AM U F (Unit ⊕ Option (TI Nat)) := do
  dbg W.toFileW 2 (cs "0x" ++ hexU (← self_).offset ++ cs ": " ++ cs e.message)
  set_ fun s => { s with offset := s.offset + 512 }
  return .inl ()
/-- The `except` clauses of `next` (:2955-2983), in their order -/
def nextErr (e : PyExc) : AM U F (Unit ⊕ Option (TI Nat)) := do
  let s ← self_
  if e.className = "EOFHeaderError" then (if s.ignoreZeros = true then skip W e else pure (.inr none))
  else if e.className = "InvalidHeaderError" then
    if s.ignoreZeros = true then skip W e else if s.offset = 0 then raise (readErr e.message) else pure (.inr none)
  else if e.className = "EmptyHeaderError" then (if s.offset = 0 then raise (readErr "empty file") else pure (.inr none))
  else if e.className = "TruncatedHeaderError" then (if s.offset = 0 then raise (readErr e.message) else pure (.inr none))
  else if e.className = "SubsequentHeaderError" then raise (readErr e.message)
  else if W.isA "Exception" e = true then
    catch_ (W.isA "ImportError") (do
      low W.zlib
      if W.isA "zlib.error" e = true then raise (readErr ("zlib error: " ++ e.message)) else raise e) fun _ => raise e
  else raise e
/-- One pass of `while True` (:2952-2984) -/
def nextPass (n : Nat) (_ : Unit) : AM U F (Unit ⊕ Option (TI Nat)) := tryX (do return .inr (some (← readOne W.toFileW n))) fun e => some (nextErr W e)
/-- From `tarinfo = None` on (:2951-2992); at most `n` passes -/
def nextRead (n : Nat) : AM U F (Option Mem) := do
  match ← loopM (nextPass W n) n () with
  | some t => do
    let m : Mem := ⟨(← self_).made, t⟩
    set_ fun s => { s with made := s.made + 1, members := if s.stream = true then s.members else s.members ++ [m] }
    return some m
  | none => do
    set_ fun s => { s with loaded := true }
    return none
/-- `next()` (:2930-2992) -/
def next (n : Nat) : AM U F (Option Mem) := do
  check (some (cs "ra"))
  match (← self_).first with
  | none => raise (noAttr (← self_).cls "firstmember")
  | some (some m) => do
    set_ fun s => { s with first := some none }
    return some m
  | some none => do
    let s ← self_
    if s.offset ≠ (← low (W.tell s.fileobj)) then
      if s.offset = 0 then return none
      else do
        low (W.seek s.fileobj (s.offset - 1))
        if (← low (W.read s.fileobj 1)) = [] then raise (readErr "unexpected end of data") else nextRead W n
    else nextRead W n
/-- `_load()` (:3037-3044); at most `n` members -/
def load (n : Nat) : AM U F Unit := do
  if (← self_).stream = false then do
    loopM (fun _ => do match ← next W n with | some _ => return .inl () | none => return .inr ()) n ()
    set_ fun s => { s with loaded := true }
  else pure ()
/-- `getmembers()` (:2220-2228), which gives the list of the object itself -/
def getmembers (n : Nat) : AM U F (List Mem) := do
  check none
  if (← self_).loaded = false then load W n else pure ()
  return (← self_).members
/-- `getnames()` (:2230-2234) -/
def getnames (n : Nat) : AM U F (List T) := do return (← getmembers W n).map (·.ti.name)
/-- `ValueError(tarinfo)`: its text is the repr of the member. -/
def notHere (t : Mem) : PyExc := .valueError (Zf.str (tiRepr (cs "TarInfo") t.id t.ti))
/-- `for member in reversed(members)` (:3020-3035) over the members from the last on; `skipping` is None when no member was given, or whether the member still has to come. -/
def findGo (normalize : Bool) (name : T) (tarinfo : Option Mem) : List Mem → Bool → AM U F (Option Mem)
  | [], skipping => match tarinfo with
    | some t => if skipping = true then raise (notHere t) else return none
    | none => return none
  | m :: r, skipping =>
    if skipping = true then findGo normalize name tarinfo r (match tarinfo with | some t => !decide (t.ti.offset = m.ti.offset) | none => true)
    else do
      let mn ← if normalize = true then low (W.normpath m.ti.name) else pure m.ti.name
      if name = mn then return some m else findGo normalize name tarinfo r false
/-- `members` and `skipping` after :3005-3016 -/
def limits (members : List Mem) : Option Mem → List Mem × Bool
  | none => (members, false)
  | some t => match members.findIdx? (fun (m : Mem) => m.id = t.id) with
    | none => (members, true)
    | some i => (members.take i, false)
/-- `_getmember(name, tarinfo, normalize)` (:2997-3035) -/
def getOne (n : Nat) (name : T) (tarinfo : Option Mem) (normalize : Bool) : AM U F (Option Mem) := do
  let members ← getmembers W n
  let name ← if normalize = true then low (W.normpath name) else pure name
  findGo W normalize name tarinfo (limits members tarinfo).1.reverse (limits members tarinfo).2
/-- `KeyError(s)`: its text is the repr of `s`. -/
def keyE (s : T) : PyExc := .keyError (Zf.str (UnicodeObj.unicodeRepr s))
/-- `getmember(name)` (:2207-2218) -/
def getmember (n : Nat) (name : T) : AM U F Mem := do
  let t ← getOne W n name none false
  let t ← if t = none ∧ name.getLast? = some 47 then getOne W n (rstrip [47] name) none false else pure t
  match t with
  | none => raise (keyE (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found"))
  | some t => return t
/-- `"/".join(filter(None, l))` -/
def joinFull (l : List T) : T := joinSl (l.filter (· ≠ []))
/-- `_find_link_target(tarinfo)` (:3055-3072) -/
def linkTarget (n : Nat) (t : Mem) : AM U F Mem := do
  let (linkname, limit) ← if issym t.ti = true then (do let d ← low (W.dirname t.ti.name); return (joinFull [d, t.ti.linkname], none)) else pure (t.ti.linkname, some t)
  match ← getOne W n linkname limit true with
  | none => raise (keyE (cs "linkname " ++ UnicodeObj.unicodeRepr linkname ++ cs " not found"))
  | some m => return m

/-! ### `__iter__` -/

/-- Where the generator stands: not begun; in `yield from self.members`, before the item `k`; in the loop with `index`; ended -/
inductive It where
  | start
  | all (k : Nat)
  | walk (index : Nat)
  | done
  deriving DecidableEq
/-- `yield from self.members`: the list as it is now -/
def stepAll (k : Nat) : AM U F (Option (Option Mem) × It) := do
  match (← self_).members[k]? with
  | some m => return (some (some m), .all (k + 1))
  | none => return (none, .done)
/-- One pass of `while True` (:3092-3103) -/
def stepWalk (n index : Nat) : AM U F (Option (Option Mem) × It) := do
  match (← self_).members[index]? with
  | some m => return (some (some m), .walk (index + 1))
  | none =>
    if (← self_).loaded = false then do
      match ← next W n with
      | none => do
        set_ fun s => { s with loaded := true }
        return (none, .done)
      | some t => return (some (some t), .walk (index + 1))
    else return (none, .done)
/-- `__iter__` (:3074-3103), up to the next `yield` or the end: what it yields, which can be None for the first (:3088-3090), or none at the end; and where it stands then -/
def iterStep (n : Nat) (it : It) : AM U F (Option (Option Mem) × It) := do
  match it with
  | .done => return (none, .done)
  | .all k => stepAll k
  | .walk k => stepWalk W n k
  | .start => do
    if (← self_).loaded = true then stepAll 0
    else match (← self_).first with
      | none => raise (noAttr (← self_).cls "firstmember")
      | some (some _) => do return (some (← next W n), .walk 1)
      | some none => stepWalk W n 0
end
end PyLean.TextLibs.Taf
