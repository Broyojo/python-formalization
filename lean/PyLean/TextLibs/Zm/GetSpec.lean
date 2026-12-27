import PyLean.TextLibs.Zm.FileSpec

/-!
What opening an archive and reading its directory do (Lib/zipfile/__init__.py:1448-1710), step by step. `num d i k` is the number in the `k` bytes from the place `i`, the lowest first.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-! ### One record of the directory -/

/-- The name of a member: UTF-8 with bit 11, else in `metadata_encoding`, else in cp437 -/
def NameSteps (utf : Bool) (d : B) (s : Zip × U) (R : ZR U β) (k : T → Zip × U → Prop) : Prop :=
  if utf = true then Val (decUtf8 d) s R fun t => k t s
  else match s.1.menc with
    | some (c :: e) => Wv.Sub (W.decode (c :: e) d) s.1 s.2 R fun t u => k t (s.1, u)
    | _ => k (decCp437 d) s
/-- The entry of a record: `c` is its 46 bytes, `i` a new ZipInfo of its name -/
def fromRecord (i : Info) (c extra comment : B) : Info := { i with
  cver := (num c 4 1 : Nat), csys := (num c 5 1 : Nat), ever := (num c 6 1 : Nat), reserved := (num c 7 1 : Nat), flags := (num c 8 2 : Nat), ctype := (num c 10 2 : Nat), rawTime := some (num c 12 2 : Nat), date := fromDos (num c 14 2) (num c 12 2),
  crc := some (num c 16 4 : Nat), csize := (num c 20 4 : Nat), fsize := (num c 24 4 : Nat), extra, comment, volume := (num c 34 2 : Nat), iattr := (num c 36 2 : Nat), eattr := (num c 38 4 : Nat), headerOffset := some (num c 42 4 : Nat) }
/-- `rest` is what is left of the data. The record has 46 bytes and the signature; then the name, the extra field and the comment follow, with the lengths that it says. The name is decoded, a version above 6.3 refused, the extra field read, with the crc of the bytes of the name; then `concat` is
added to the place of the header, the entry is a new object at the end of the list, and the one of its name. -/
def RecordSteps (concat : Int) : Int × B → Zip × U → ZR U (Int × B) → Prop := fun a s R =>
  let c := a.2.take 46
  if c.length ≠ 46 then Err R (badZip "Truncated central directory") s
  else if c.take 4 ≠ [80, 75, 1, 2] then Err R (badZip "Bad magic number for central directory") s
  else Print W (s.1.debug > 2) (cs "centdir") ([num c 4 1, num c 5 1, num c 6 1, num c 7 1, num c 8 2, num c 10 2, num c 12 2, num c 14 2, num c 16 4, num c 20 4, num c 24 4, num c 28 2, num c 30 2, num c 32 2, num c 34 2, num c 36 2, num c 38 4, num c 42 4].map fun (n : Nat) => (n : Int)) s R fun s =>
    let nl := num c 28 2; let el := num c 30 2; let cl := num c 32 2
    let raw := (a.2.drop 46).take nl; let more := (a.2.drop 46).drop nl
    NameSteps W (bit (num c 8 2 : Nat) 11) raw s R fun name s => Wv.Sub (newInfo W.os name) s.1 s.2 R fun i u =>
    let i := fromRecord i c (more.take el) ((more.drop el).take cl)
    if num c 6 1 > 63 then Err R (.named "NotImplementedError" (str (cs "zip file version " ++ Zf.dec (num c 6 1 / 10 : Nat) ++ [46] ++ Zf.dec (num c 6 1 % 10 : Nat)))) (s.1, u)
    else Wv.Sub (within i (decodeExtra W.os W.warn (W.crc raw 0))) s.1 u R fun x u =>
      let i := { x.2 with headerOffset := x.2.headerOffset.map (· + concat) }
      let z := { s.1 with objs := s.1.objs ++ [i], files := s.1.files ++ [s.1.objs.length], names := putName s.1.names i.name s.1.objs.length }
      let total := a.1 + 46 + nl + el + cl
      Print W (s.1.debug > 2) (cs "total") [total] (z, u) R fun s => Ret R (total, (more.drop el).drop cl) s
theorem cd_fields (d : B) : unpack fmtCD (d.drop 4) = [num d 4 1, num d 5 1, num d 6 1, num d 7 1, num d 8 2, num d 10 2, num d 12 2, num d 14 2, num d 16 4, num d 20 4, num d 24 4, num d 28 2, num d 30 2, num d 32 2, num d 34 2, num d 36 2, num d 38 4, num d 42 4] := by
  simp [fmtCD, unpack, F.size, num, List.drop_drop]
theorem name_iff (utf : Bool) (d : B) (s : Zip × U) (R : ZR U β) (k : T → Zip × U → Prop) : Then (decodeName W utf d s) R k ↔ NameSteps W utf d s R k := by
  unfold NameSteps Val decodeName
  ways [Wv.lift_iff]
  refine ite_iff Iff.rfl ?_
  rcases s.1.menc with _ | _ | ⟨c, e⟩ <;> simp
theorem name_congr {utf : Bool} {d : B} {s : Zip × U} {R : ZR U β} {k k' : T → Zip × U → Prop} (h : ∀ t s, k t s ↔ k' t s) : NameSteps W utf d s R k ↔ NameSteps W utf d s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
macro "goz" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine Wv.sub_congr fun _ _ => ?_
  | refine Wv.within_congr fun _ _ _ => ?_
  | refine then_congr fun _ _ => ?_
  | refine name_congr _ fun _ _ => ?_
  | refine ite_iff ?_ ?_)
theorem record_only (concat : Int) : Only (RecordSteps W concat) fun a => oneRecord W concat a.1 a.2 := by
  intro a s R
  rw [then_run]
  simp only [oneRecord, RecordSteps, cd_fields, List.getD_cons_zero, List.getD_cons_succ, sigCentral, tooNew, notImpl]
  ways [name_iff, newObj, ofRecord, fromRecord, Print]
  goz

/-! ### `_RealGetContents` -/

/-- As long as the lengths of the records before are less than the size of the directory, another record is read. -/
def Records (concat size : Int) : Nat → Int → B → Zip × U → ZR U β → (Zip × U → Prop) → Prop
  | 0, _, _, s, R, _ => Err R .modelFuel s
  | n + 1, total, rest, s, R, k => if total < size then Then (oneRecord W concat total rest s) R fun a s => Records concat size n a.1 a.2 s R k else k s
theorem records_iff (concat size : Int) (R : ZR U β) (k : Zip × U → Prop) : ∀ n total rest s, Then (records W concat size n total rest s) R (fun _ => k) ↔ Records W concat size n total rest s R k
  | 0, total, rest, s => by simp only [records, Records, then_raise, Err]
  | n + 1, total, rest, s => by
    simp only [records, Records]
    ways [records_iff concat size R k n]
/-- The first entry of the list ends at `e`, each other one where the header of the one before it begins. -/
def endsOf : List Nat → Int → List Info → List Info
  | [], _, o => o
  | r :: l, e, o => endsOf l ((o.getD r {}).headerOffset.getD 0) (o.modify r fun i => { i with endOffset := some e })
theorem getD_modify (f : Info → Info) (hf : ∀ i, (f i).headerOffset = i.headerOffset) : ∀ (o : List Info) (r q : Nat), ((o.modify r f).getD q {}).headerOffset = (o.getD q {}).headerOffset := by
  intro o r q
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : r = q
  · subst h; cases o[r]? <;> simp [hf]
  · simp [h]
theorem setEnds_eq : ∀ (l : List Nat) (e : Int) (z : Zip) (u : U), setEnds l e (z, u) = (.ok (), { z with objs := endsOf l e z.objs }, u)
  | [], _, _, _ => rfl
  | r :: l, e, z, u => by
    simp only [setEnds, bind_run, setObj, set_, self_, offsetOf, Zip.obj]
    rw [setEnds_eq l, getD_modify (fun i => { i with endOffset := some e }) (fun _ => rfl)]; rfl
theorem setEnds_iff (l : List Nat) (e : Int) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (setEnds l e s) R k ↔ k () ({ s.1 with objs := endsOf l e s.1.objs }, s.2) := by
  rw [show s = (s.1, s.2) from rfl, setEnds_eq, then_ok]
/-- `sorted` by a key: the same names, in the order of the keys, and names of equal keys as they were -/
def SortSpec (f : (Nat → Int) → List Nat → List Nat) : Prop := ∀ key l, (f key l).Perm l ∧ (f key l).Pairwise (fun a b => key a ≤ key b) ∧ ∀ c, (f key l).filter (fun a => key a = c) = l.filter fun a => key a = c
theorem insert_perm (key : Nat → Int) (x : Nat) : ∀ l, (insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: r => by
    unfold insertBy; split
    · exact .refl _
    · exact ((insert_perm key x r).cons y).trans (.swap _ _ _)
theorem insert_sorted (key : Nat → Int) (x : Nat) : ∀ l, l.Pairwise (fun a b => key a ≤ key b) → (insertBy key x l).Pairwise fun a b => key a ≤ key b
  | [], _ => by simp [insertBy]
  | y :: r, h => by
    rw [List.pairwise_cons] at h
    unfold insertBy; split
    · rename_i hx
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hx
      · exact Int.le_trans hx (h.1 a ha)
    · rename_i hx
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, insert_sorted key x r h.2⟩
      rcases List.mem_cons.1 ((insert_perm key x r).mem_iff.1 ha) with rfl | ha
      · omega
      · exact h.1 a ha
theorem insert_stable (key : Nat → Int) (x : Nat) (c : Int) : ∀ l, (insertBy key x l).filter (fun a => key a = c) = (x :: l).filter fun a => key a = c
  | [] => rfl
  | y :: r => by
    unfold insertBy; split
    · rfl
    · rename_i hx
      have ih := insert_stable key x c r
      simp only [List.filter_cons, decide_eq_true_eq] at ih ⊢
      rw [ih]
      by_cases h1 : key x = c <;> by_cases h2 : key y = c <;> simp [h1, h2]
      omega
theorem sort_proven : SortSpec sortBy := by
  intro key l
  induction l with
  | nil => exact ⟨.refl _, .nil, fun _ => rfl⟩
  | cons x r ih =>
    refine ⟨(insert_perm key x _).trans (ih.1.cons x), insert_sorted key x _ ih.2.1, fun c => ?_⟩
    show (insertBy key x (sortBy key r)).filter _ = _
    rw [insert_stable, List.filter_cons, List.filter_cons, ih.2.2 c]
/-- What follows when the end of the archive has been found -/
def FoundSteps (n : Nat) (e : End) (s : Zip × U) (R : ZR U Unit) : Prop :=
  Print W (s.1.debug > 1) (cs "endrec") [e.disk, e.start, e.here, e.total, e.size, e.offset, e.clen, e.loc] s R fun s =>
  Wv.Sub (handlePrepended W.print e s.1.debug) { s.1 with comment := e.comment } s.2 R fun p u =>
  let z := { s.1 with comment := e.comment, startDir := p.1 + p.2 }
  if p.1 + p.2 < 0 then Err R (badZip "Bad offset for central directory") (z, u)
  else Wv.Sub (W.seek n (p.1 + p.2) (some 0)) z u R fun _ u => Wv.Sub (W.read n e.size) z u R fun data u =>
    Records W p.2 e.size (data.length + 2) 0 data (z, u) R fun s => Ret R () ({ s.1 with objs := endsOf (sortBy (fun r => ((s.1.objs.getD r {}).headerOffset.getD 0)) s.1.files).reverse s.1.startDir s.1.objs }, s.2)
/-- An archive without a file, or one with a file that cannot seek, is an AttributeError. An OSError of `_EndRecData`, or that it finds nothing, is a BadZipFile. The comment and the begin of the directory are set, the latter also if it is before the file, which is refused; the directory is read in one
step of the size that the record says, and its records become entries. At the end the entry whose header is last ends where the directory begins, and each other one where the next header begins. -/
def ContentsSteps : Unit → Zip × U → ZR U Unit → Prop := fun _ s R => match s.1.fp with
  | none => Err R (.named "AttributeError" "'NoneType' object has no attribute 'seek'") s
  | some (.tl _) => Err R (.named "AttributeError" "'_Tellable' object has no attribute 'seek'") s
  | some (.raw n) => Tries (endRecData (asFp W n) s.2) (fun e u => match e with
      | none => Err R (badZip "File is not a zip file") (s.1, u)
      | some e => FoundSteps W n e (s.1, u) R) fun e u => if W.isOS e = true then Err R (badZip "File is not a zip file") (s.1, u) else Err R e (s.1, u)
theorem low_tries (m : M U α) (s : Zip × U) (k : α → Zip × U → Prop) (h : PyExc → Zip × U → Prop) : Tries (low m s) k h ↔ Tries (m s.2) (fun a u => k a (s.1, u)) fun e u => h e (s.1, u) := by
  unfold low; rcases m s.2 with ⟨e | a, u⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
theorem contents_only : Only (ContentsSteps W) fun _ => realGet W := by
  intro a s R
  rw [then_run]
  simp only [realGet, ContentsSteps]
  ways []
  rcases s.1.fp with _ | n | t <;> dsimp only
  · ways []; exact Iff.rfl
  · ways [then_try, low_tries]
    refine tries_congr (fun e u => ?_) fun e u => ?_
    · rcases e with _ | e <;> dsimp only
      · ways []; exact Iff.rfl
      · unfold FoundSteps
        ways [records_iff, Print, setEnds_iff]
        by_cases hd : s.1.debug > 1 <;> simp only [hd, if_true, if_false] <;> goz
    · by_cases h : W.isOS e = true <;> simp only [h, if_true, if_false, Bool.false_eq_true]
      ways []; exact Iff.rfl
  · ways []; exact Iff.rfl
end
end PyLean.TextLibs.Zm
