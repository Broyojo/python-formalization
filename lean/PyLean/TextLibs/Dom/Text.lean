import PyLean.TextLibs.Dom.Attr

/-! `CharacterData` and `Text` (Lib/xml/dom/minidom.py:1032-1190) -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

def H.sData (h : H) (n : Nat) (v : T) : H := h.upd n fun x => { x with data := v }
def indexErr (m : String) : E := err "IndexSizeErr" m
/-- The tests of the offset that four methods begin with -/
def offsetOk (off : Int) (d : T) : Option E :=
  if off < 0 then some (indexErr "offset cannot be negative")
  else if off ≥ d.length then some (indexErr "offset cannot be beyond end of data")
  else none
/-- `s[i:]` and `s[:i]` for i ≥ 0 -/
def from_ (s : T) (i : Int) : T := s.drop i.toNat
def upto (s : T) (i : Int) : T := s.take i.toNat

/-- `substringData` (:1061-1068) -/
def substringData (n : Nat) (off count : Int) (h : H) : R T := match offsetOk off (h.nd n).data with
  | some e => (.error e, h)
  | none => if count < 0 then (.error (indexErr "count cannot be negative"), h)
    else (.ok (from_ (upto (h.nd n).data (off + count)) off), h)
/-- `appendData` (:1070-1071) -/
def appendData (n : Nat) (arg : T) (h : H) : R Unit := (.ok (), h.sData n ((h.nd n).data ++ arg))
/-- `insertData` (:1073-1080) -/
def insertData (n : Nat) (off : Int) (arg : T) (h : H) : R Unit := match offsetOk off (h.nd n).data with
  | some e => (.error e, h)
  | none => if arg ≠ [] then (.ok (), h.sData n (upto (h.nd n).data off ++ arg ++ from_ (h.nd n).data off)) else (.ok (), h)
/-- `deleteData` (:1082-1090) -/
def deleteData (n : Nat) (off count : Int) (h : H) : R Unit := match offsetOk off (h.nd n).data with
  | some e => (.error e, h)
  | none => if count < 0 then (.error (indexErr "count cannot be negative"), h)
    else if count ≠ 0 then (.ok (), h.sData n (upto (h.nd n).data off ++ from_ (h.nd n).data (off + count))) else (.ok (), h)
/-- `replaceData` (:1092-1101) -/
def replaceData (n : Nat) (off count : Int) (arg : T) (h : H) : R Unit := match offsetOk off (h.nd n).data with
  | some e => (.error e, h)
  | none => if count < 0 then (.error (indexErr "count cannot be negative"), h)
    else if count ≠ 0 then (.ok (), h.sData n (upto (h.nd n).data off ++ arg ++ from_ (h.nd n).data (off + count))) else (.ok (), h)

/-- `newText = self.__class__(); newText.data = self.data[offset:]; newText.ownerDocument = self.ownerDocument` (:1116-1118) -/
def splitNew (n : Nat) (off : Int) (h : H) : Nat × H :=
  let (t, h) := newText (h.nd n).ty h
  let h := h.sData t (from_ (h.nd n).data off)
  (t, h.upd t fun x => { x with doc := (h.nd n).doc })
/-- `Text.splitText` (:1113-1126) -/
def splitText (n : Nat) (off : Int) (h : H) : R Nat :=
  if off < 0 ∨ off > (h.nd n).data.length then (.error (indexErr "illegal offset value"), h) else
  let (t, h) := splitNew n off h
  let next := (h.nd n).next
  bnd (match (h.nd n).parent with
    | none => (.ok (), h)
    | some p =>
      if n ∈ (h.nd p).kids then
        match next with
        | none => bnd (appendChild 2 p t h) fun _ h => (.ok (), h)
        | some r => bnd (insertBefore 2 p t (some r) h) fun _ h => (.ok (), h)
      else (.ok (), h)) fun _ h =>
  (.ok t, h.sData n (upto (h.nd n).data off))

def isText (t : Nat) : Bool := t == 3 || t == 4
/-- The two loops of `_get_wholeText` (:1136-1148); the number bounds the steps. -/
def textBack (h : H) : Nat → Option Nat → List T → Option (List T)
  | _, none, l => some l
  | 0, some _, _ => none
  | n + 1, some x, l => if isText (h.nd x).ty = true then textBack h n (h.nd x).prev ((h.nd x).data :: l) else some l
def textOn (h : H) : Nat → Option Nat → List T → Option (List T)
  | _, none, l => some l
  | 0, some _, _ => none
  | n + 1, some x, l => if isText (h.nd x).ty = true then textOn h n (h.nd x).next (l ++ [(h.nd x).data]) else some l
/-- `Text._get_wholeText` (:1133-1149) -/
def wholeText (fuel n : Nat) (h : H) : R T :=
  match textBack h fuel (h.nd n).prev [(h.nd n).data] with
  | none => (.error outOfFuel, h)
  | some l => match textOn h fuel (h.nd n).next l with
    | none => (.error outOfFuel, h)
    | some l => (.ok l.flatten, h)

/-- `parent.removeChild(n)` for a parent that may be None -/
def parentRemove (p : Option Nat) (n : Nat) (h : H) : R Unit := match p with
  | none => (.error (noneHas "removeChild"), h)
  | some p => bnd (removeChild p n h) fun _ h => (.ok (), h)
/-- The two loops of `replaceWholeText` (:1156-1162, :1166-1172) -/
def dropBack (p : Option Nat) : Nat → Option Nat → H → R Unit
  | _, none, h => (.ok (), h)
  | 0, some _, h => (.error outOfFuel, h)
  | k + 1, some n, h => if isText (h.nd n).ty = true then
      let next := (h.nd n).prev
      bnd (parentRemove p n h) fun _ h => dropBack p k next h
    else (.ok (), h)
def dropOn (p : Option Nat) : Nat → Option Nat → H → R Unit
  | _, none, h => (.ok (), h)
  | 0, some _, h => (.error outOfFuel, h)
  | k + 1, some n, h => if isText (h.nd n).ty = true then
      let next := (h.nd n).next
      bnd (parentRemove p n h) fun _ h => dropOn p k next h
    else (.ok (), h)
/-- `Text.replaceWholeText` (:1151-1177) -/
def replaceWholeText (fuel self : Nat) (content : T) (h : H) : R (Option Nat) :=
  let parent := (h.nd self).parent
  bnd (dropBack parent fuel (h.nd self).prev h) fun _ h =>
  let n := (h.nd self).next
  bnd (if content = [] then parentRemove parent self h else (.ok (), h)) fun _ h =>
  bnd (dropOn parent fuel n h) fun _ h =>
  if content ≠ [] then (.ok (some self), h.sData self content) else (.ok none, h)
end PyLean.TextLibs.Dom
