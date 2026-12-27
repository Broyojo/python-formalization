import PyLean.TextLibs.Tar.Walk

/-!
The statements about how the members are read and found: each step with what comes after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F α : Type} {W : WalkW U F} {h : PyExc → TF F × U → Prop} {s : TF F × U}
theorem tries_onTar {m : M (Tar × U) α} {k : α → TF F × U → Prop} : Tries (onTar m s) k h ↔ Tries (m (tarOf s.1, s.2)) (fun a t => k a (putTar s.1 t.1, t.2)) fun e t => h e (putTar s.1 t.1, t.2) := by
  unfold onTar; rcases m (tarOf s.1, s.2) with ⟨e | a, t⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
/-- `TarInfo.fromtarfile` reads the next member from the file of the archive; what it does to offset and pax_headers, it does to the archive. -/
def ReadMemIs (W : FileW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : TI Nat → TF F × U → Prop) : Prop :=
  FromIs (rwOf W s.1.fileobj) n n true (tarOf s.1, s.2) (fun t r => k t (putTar s.1 r.1, r.2)) fun e r => h e (putTar s.1 r.1, r.2)
theorem readOne_iff {V : FileW U F} {n : Nat} {k : TI Nat → TF F × U → Prop} : Tries (readOne V n s) k h ↔ ReadMemIs V n h s k := by
  unfold readOne ReadMemIs; pushO [tries_onTar]; exact (from_iff _).symm
/-- The line for a block that is left out, and 512 more for the offset -/
def SkipIs (W : WalkW U F) (e : PyExc) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit ⊕ Option (TI Nat) → TF F × U → Prop) : Prop :=
  DbgIs W.toFileW 2 (cs "0x" ++ hexU s.1.offset ++ cs ": " ++ cs e.message) h s fun _ s => k (.inl ()) ({ s.1 with offset := s.1.offset + 512 }, s.2)
theorem skip_iff {e : PyExc} {k : Unit ⊕ Option (TI Nat) → TF F × U → Prop} : Tries (skip W e s) k h ↔ SkipIs W e h s k := by
  unfold skip SkipIs; pushO [dbg_iff]
/-- What an exception of the read is: with ignore_zeros a block of zeros or a bad header is left out (`.inl`); at the start of the archive a bad, a short or no header is a ReadError; later each of them is the end (`.inr none`), as is a block of zeros anywhere; a SubsequentHeaderError is always a ReadError.
Of any other Exception: a zlib.error is a ReadError; it goes on as it is otherwise, and also if zlib cannot be imported. -/
def NextErrIs (W : WalkW U F) (e : PyExc) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit ⊕ Option (TI Nat) → TF F × U → Prop) : Prop :=
  if e.className = "EOFHeaderError" then (if s.1.ignoreZeros = true then SkipIs W e h s k else k (.inr none) s)
  else if e.className = "InvalidHeaderError" then
    if s.1.ignoreZeros = true then SkipIs W e h s k else if s.1.offset = 0 then h (.named "ReadError" e.message) s else k (.inr none) s
  else if e.className = "EmptyHeaderError" then (if s.1.offset = 0 then h (.named "ReadError" "empty file") s else k (.inr none) s)
  else if e.className = "TruncatedHeaderError" then (if s.1.offset = 0 then h (.named "ReadError" e.message) s else k (.inr none) s)
  else if e.className = "SubsequentHeaderError" then h (.named "ReadError" e.message) s
  else if W.isA "Exception" e = true then
    let g := fun x s => if W.isA "ImportError" x = true then h e s else h x s
    Out g W.zlib s fun _ s => if W.isA "zlib.error" e = true then g (.named "ReadError" ("zlib error: " ++ e.message)) s else g e s
  else h e s
theorem nextErr_iff {e : PyExc} {k : Unit ⊕ Option (TI Nat) → TF F × U → Prop} : Tries (nextErr W e s) k h ↔ NextErrIs W e h s k := by
  unfold nextErr NextErrIs readErr
  pushO [skip_iff, tries_catch]
/-- The next header that is read; without one: `loaded` is set. A member is put behind the others, unless `stream` is set. -/
def NextReadIs (W : WalkW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  Loop h (fun (_ : Unit) s k => ReadMemIs W.toFileW n (fun e s => NextErrIs W e h s k) s fun t s => k (.inr (some t)) s) n () s fun r s => match r with
    | none => k none ({ s.1 with loaded := true }, s.2)
    | some t => k (some ⟨s.1.made, t⟩) ({ s.1 with made := s.1.made + 1, members := s.1.members ++ (if s.1.stream = true then [] else [⟨s.1.made, t⟩]) }, s.2)
theorem nextRead_iff {n : Nat} {k : Option Mem → TF F × U → Prop} : Tries (nextRead W n s) k h ↔ NextReadIs W n h s k := by
  unfold nextRead NextReadIs; rw [tries_bind]
  refine Iff.symm ((loop_iff (h := h) (body := nextPass W n) (fun _ s k => ?_) n () s _).trans (tries_congr (fun r s => ?_) fun _ _ => Iff.rfl))
  · unfold nextPass; pushO [readOne_iff, nextErr_iff]
  · cases r with
    | none => pushO []
    | some t => pushO []; cases s.1.stream <;> simp
/-- For mode r or a. The first member that `__init__` has read comes first, once. Else, if the file does not stand at the offset: at offset 0 there is no member; otherwise the byte before the offset is read, and if there is none it is a ReadError. Then the next header is read. -/
def NextIs (W : WalkW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  CheckIs (some (cs "ra")) h s fun _ s => match s.1.first with
    | none => h (.named "AttributeError" (Zf.str (cs "'" ++ s.1.cls ++ cs "' object has no attribute 'firstmember'"))) s
    | some (some m) => k (some m) ({ s.1 with first := some none }, s.2)
    | some none => Out h (W.tell s.1.fileobj) s fun p s =>
      if s.1.offset = p then NextReadIs W n h s k else if s.1.offset = 0 then k none s
      else Out h (W.seek s.1.fileobj (s.1.offset - 1)) s fun _ s => Out h (W.read s.1.fileobj 1) s fun b s =>
        if b = [] then h (.named "ReadError" "unexpected end of data") s else NextReadIs W n h s k
theorem next_iff {n : Nat} {k : Option Mem → TF F × U → Prop} : Tries (next W n s) k h ↔ NextIs W n h s k := by
  unfold next NextIs; pushO [check_iff]
  refine check_congr fun _ s => ?_
  rcases s.1.first with _ | _ | m
  · pushO [noAttr, List.append_assoc]; rfl
  · pushO [nextRead_iff]; refine tries_congr (fun p u => ?_) fun _ _ => Iff.rfl
    exact ite_swap' Iff.rfl (ite_iff Iff.rfl Iff.rfl) Iff.rfl
  · pushO []
/-- Unless `stream` is set: next is called until there is no member; then `loaded` is set. -/
def LoadIs (W : WalkW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.stream = true then k () s
  else Loop h (fun (_ : Unit) s k => NextIs W n h s fun m s => k (if m = none then .inr () else .inl ()) s) n () s fun _ s => k () ({ s.1 with loaded := true }, s.2)
theorem load_iff {n : Nat} {k : Unit → TF F × U → Prop} : Tries (load W n s) k h ↔ LoadIs W n h s k := by
  unfold load LoadIs; pushO []
  refine ite_swap' (by simp) ?_ Iff.rfl
  refine Iff.symm (loop_iff (fun _ s k => ?_) n () s _)
  rw [tries_bind, ← next_iff]; refine tries_congr (fun m s => ?_) fun _ _ => Iff.rfl
  cases m <;> simp [tries_pure]
/-- For an archive that is not closed; the members are loaded if they are not. The list is that of the archive. -/
def MembersIs (W : WalkW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : List Mem → TF F × U → Prop) : Prop :=
  CheckIs none h s fun _ s => if s.1.loaded = true then k s.1.members s else LoadIs W n h s fun _ s => k s.1.members s
theorem members_iff {n : Nat} {k : List Mem → TF F × U → Prop} : Tries (getmembers W n s) k h ↔ MembersIs W n h s k := by
  unfold getmembers MembersIs; pushO [check_iff, load_iff]
  exact check_congr fun _ s => ite_swap' (by simp) Iff.rfl Iff.rfl
theorem members_congr {n : Nat} {k k' : List Mem → TF F × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : MembersIs W n h s k ↔ MembersIs W n h s k' := by
  have : k = k' := by funext a s; exact propext (H a s)
  rw [this]
def NamesIs (W : WalkW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : List T → TF F × U → Prop) : Prop := MembersIs W n h s fun l s => k (l.map fun m => m.ti.name) s
theorem names_iff {n : Nat} {k : List T → TF F × U → Prop} : Tries (getnames W n s) k h ↔ NamesIs W n h s k := by
  unfold getnames NamesIs; pushO [members_iff]
/-- The first of these members with the name; with `normalize`, normpath of the name of each up to it is asked for. -/
def LookIs (W : WalkW U F) (normalize : Bool) (name : T) (h : PyExc → TF F × U → Prop) : List Mem → TF F × U → (Option Mem → TF F × U → Prop) → Prop
  | [], s, k => k none s
  | m :: r, s, k =>
    let j := fun (n : T) s => if n = name then k (some m) s else LookIs W normalize name h r s k
    if normalize = true then Out h (W.normpath m.ti.name) s j else j m.ti.name s
/-- The members that are looked through, the last first: all; or those before the member that is given; or, if it is none of the archive, those before the last with the same offset, and none if there is none -/
def before (t : Option Mem) (l : List Mem) : Option (List Mem) := match t with
  | none => some l.reverse
  | some t => if ∃ m ∈ l, m.id = t.id then some (l.takeWhile fun m => m.id ≠ t.id).reverse else if ∃ m ∈ l, m.ti.offset = t.ti.offset then some ((l.reverse.dropWhile fun m => m.ti.offset ≠ t.ti.offset).drop 1) else none
theorem look_iff {normalize : Bool} {name : T} {t : Option Mem} : ∀ (l : List Mem) (s : TF F × U) (k : Option Mem → TF F × U → Prop), Tries (findGo W normalize name t l false s) k h ↔ LookIs W normalize name h l s k
  | [], s, k => by cases t <;> (unfold findGo LookIs; pushO []; try simp only [Bool.false_eq_true, ite_false])
  | m :: r, s, k => by
    unfold findGo LookIs; rw [ite_eq_right (by decide)]
    have e : ∀ (n : T) (s : TF F × U), Tries ((if name = n then return some m else findGo W normalize name t r false : AM U F (Option Mem)) s) k h ↔ if n = name then k (some m) s else LookIs W normalize name h r s k := fun n s => by
      rw [tries_ite, tries_pure]; exact ite_iff' eq_comm Iff.rfl (look_iff r s k)
    cases normalize
    · rw [tries_ite, ite_eq_right (by decide), ite_eq_right (by decide), tries_bind, tries_pure]; exact e _ _
    · rw [tries_ite, ite_eq_left rfl, ite_eq_left rfl, tries_bind, tries_low]; exact tries_congr (fun n u => e n _) fun _ _ => Iff.rfl
theorem skip_find {normalize : Bool} {name : T} {t : Mem} : ∀ (l : List Mem) (s : TF F × U) (k : Option Mem → TF F × U → Prop), Tries (findGo W normalize name (some t) l true s) k h ↔
    if ∃ m ∈ l, m.ti.offset = t.ti.offset then LookIs W normalize name h ((l.dropWhile fun m => m.ti.offset ≠ t.ti.offset).drop 1) s k else h (notHere t) s
  | [], s, k => by unfold findGo; simp only [ite_true, tries_raise]; rw [ite_eq_right (by simp)]
  | m :: r, s, k => by
    unfold findGo; rw [ite_eq_left rfl]; dsimp only
    by_cases c : m.ti.offset = t.ti.offset
    · rw [ite_eq_left ⟨m, List.mem_cons_self, c⟩, List.dropWhile_cons, ite_eq_right (by simp [c]), decide_eq_true c.symm]; exact look_iff r s k
    · have d : (m :: r).dropWhile (fun m => decide (m.ti.offset ≠ t.ti.offset)) = r.dropWhile fun m => decide (m.ti.offset ≠ t.ti.offset) := by rw [List.dropWhile_cons]; simp [c]
      rw [d, decide_eq_false (fun x => c x.symm)]; refine (skip_find r s k).trans (ite_iff' ?_ Iff.rfl Iff.rfl)
      simp [c]
/-- `_getmember`: the last of these members with the name. If the member that is given is not there, neither itself nor one with its offset, it is a ValueError with it; normpath of the name is asked for before that. -/
def GetOneIs (W : WalkW U F) (n : Nat) (name : T) (t : Option Mem) (normalize : Bool) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option Mem → TF F × U → Prop) : Prop :=
  MembersIs W n h s fun l s =>
    let j := fun name s => match before t l, t with
      | some l, _ => LookIs W normalize name h l s k
      | none, some t => h (.valueError (Zf.str (cs "<TarInfo " ++ UnicodeObj.unicodeRepr t.ti.name ++ cs " at " ++ hexT t.id ++ cs ">"))) s
      | none, none => True
    if normalize = true then Out h (W.normpath name) s j else j name s
theorem take_while {l : List Mem} {t : Mem} : match l.findIdx? (fun m => m.id = t.id) with | none => ¬∃ m ∈ l, m.id = t.id | some i => (∃ m ∈ l, m.id = t.id) ∧ l.take i = l.takeWhile fun m => m.id ≠ t.id := by
  induction l with
  | nil => simp
  | cons m l ih =>
    by_cases c : m.id = t.id
    · simp [List.findIdx?_cons, c]
    · simp only [List.findIdx?_cons, c, decide_false, Bool.false_eq_true, ite_false]
      revert ih; cases l.findIdx? (fun m => decide (m.id = t.id)) with
      | none => simp [c]
      | some i => simp only [Option.map_some]; rintro ⟨⟨m', a, b⟩, h2⟩
                  exact ⟨⟨m', List.mem_cons_of_mem _ a, b⟩, by rw [List.take_succ_cons, h2, List.takeWhile_cons, ite_eq_left (by simp [c])]⟩
theorem getOne_iff {n : Nat} {name : T} {t : Option Mem} {normalize : Bool} {k : Option Mem → TF F × U → Prop} : Tries (getOne W n name t normalize s) k h ↔ GetOneIs W n name t normalize h s k := by
  unfold getOne GetOneIs; rw [tries_bind, members_iff]
  refine members_congr fun l s => ?_
  dsimp only
  have go : ∀ (name : T) (s : TF F × U), Tries (findGo W normalize name t (limits l t).1.reverse (limits l t).2 s) k h ↔
      match before t l, t with
      | some l, _ => LookIs W normalize name h l s k
      | none, some t => h (.valueError (Zf.str (cs "<TarInfo " ++ UnicodeObj.unicodeRepr t.ti.name ++ cs " at " ++ hexT t.id ++ cs ">"))) s
      | none, none => True := by
    intro name s; cases t with
    | none => exact look_iff _ _ _
    | some t =>
      have w := take_while (l := l) (t := t); unfold before limits; dsimp only; revert w
      cases l.findIdx? (fun m => decide (m.id = t.id)) with
      | some i => intro w; dsimp only; rw [ite_eq_left w.1, w.2]; exact look_iff _ _ _
      | none =>
        intro w; dsimp only at w ⊢; rw [ite_eq_right w]; refine (skip_find _ _ _).trans ?_
        simp only [List.mem_reverse]
        by_cases c : ∃ m ∈ l, m.ti.offset = t.ti.offset
        · rw [ite_eq_left c, ite_eq_left c]
        · rw [ite_eq_right c, ite_eq_right c]; exact Iff.rfl
  rw [tries_ite]; refine ite_iff ?_ ?_
  · rw [tries_bind, tries_low]; exact tries_congr (fun nm u => go nm _) fun _ _ => Iff.rfl
  · rw [tries_bind, tries_pure]; exact go name s
/-- getmember: the last member with the name; if there is none and the name ends in '/', the last with the name without any '/' at its end; else a KeyError with the name -/
def GetmemberIs (W : WalkW U F) (n : Nat) (name : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Mem → TF F × U → Prop) : Prop :=
  let last := fun (m : Option Mem) s => match m with
    | some m => k m s
    | none => h (.keyError (Zf.str (UnicodeObj.unicodeRepr (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found")))) s
  GetOneIs W n name none false h s fun m s => if m = none ∧ name.getLast? = some 47 then GetOneIs W n (bare name) none false h s last else last m s
theorem oneIs_congr {n : Nat} {name : T} {t : Option Mem} {b : Bool} {k k' : Option Mem → TF F × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : GetOneIs W n name t b h s k ↔ GetOneIs W n name t b h s k' := by
  have : k = k' := by funext a s; exact propext (H a s)
  rw [this]
theorem getmember_iff {n : Nat} {name : T} {k : Mem → TF F × U → Prop} : Tries (getmember W n name s) k h ↔ GetmemberIs W n name h s k := by
  unfold getmember GetmemberIs; simp only [tries_bind, getOne_iff]
  have last : ∀ (m : Option Mem) (s : TF F × U), Tries ((match m with | none => raise (keyE (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found")) | some t => return t : AM U F Mem) s) k h ↔ match m with
    | some m => k m s
    | none => h (.keyError (Zf.str (UnicodeObj.unicodeRepr (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found")))) s := by
    intro m s; cases m
    · exact tries_raise
    · exact tries_pure
  refine oneIs_congr fun m s => ?_
  rw [tries_ite]; refine ite_iff ?_ ?_
  · rw [tries_bind, getOne_iff, rstrip_47]; exact oneIs_congr last
  · rw [tries_bind, tries_pure]; exact last m s
/-- For a symbolic link: the parts that are not empty of dirname of its name and its linkname, with '/' between them, are looked for in the whole archive; for another member its linkname in the archive before it. The names are compared after normpath. A name that is not there is a KeyError with it. -/
def TargetIs (W : WalkW U F) (n : Nat) (t : Mem) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Mem → TF F × U → Prop) : Prop :=
  let find := fun (name : T) lim s => GetOneIs W n name lim true h s fun m s => match m with
    | some m => k m s
    | none => h (.keyError (Zf.str (UnicodeObj.unicodeRepr (cs "linkname " ++ UnicodeObj.unicodeRepr name ++ cs " not found")))) s
  if t.ti.type = cs "2" then Out h (W.dirname t.ti.name) s fun d s => find (if d = [] then t.ti.linkname else if t.ti.linkname = [] then d else d ++ 47 :: t.ti.linkname) none s
  else find t.ti.linkname (some t) s
theorem joinFull_two (a b : T) : joinFull [a, b] = if a = [] then b else if b = [] then a else a ++ 47 :: b := by
  unfold joinFull; by_cases ha : a = [] <;> by_cases hb : b = [] <;> simp [ha, hb, joinSl]
theorem target_iff {n : Nat} {t : Mem} {k : Mem → TF F × U → Prop} : Tries (linkTarget W n t s) k h ↔ TargetIs W n t h s k := by
  unfold linkTarget TargetIs
  have fin : ∀ (name : T) lim (s : TF F × U), Tries ((do match ← getOne W n name lim true with | none => raise (keyE (cs "linkname " ++ UnicodeObj.unicodeRepr name ++ cs " not found")) | some m => return m : AM U F Mem) s) k h ↔ GetOneIs W n name lim true h s fun m s => match m with
    | some m => k m s
    | none => h (.keyError (Zf.str (UnicodeObj.unicodeRepr (cs "linkname " ++ UnicodeObj.unicodeRepr name ++ cs " not found")))) s := by
    intro name lim s; rw [tries_bind, getOne_iff]; refine oneIs_congr fun m s => ?_
    cases m
    · exact tries_raise
    · exact tries_pure
  rw [tries_ite]; refine ite_iff' (by unfold issym; rw [decide_eq_true_eq]; exact Iff.rfl) ?_ ?_
  · rw [tries_bind, tries_bind, tries_low]; refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_pure, ← joinFull_two]; exact fin _ _ _
  · rw [tries_bind, tries_pure]; exact fin _ _ _

/-! ### `__iter__` -/

/-- After the end there is nothing more. In a loaded archive the items of the list `members` come, each as the list is at that time. In another the first is what next gives, if `firstmember` is there, and then, or else from the start, the item `index` of `members`, if there is one, or if not and the archive is not loaded now what next gives; without a member it is loaded, and the end. -/
def IterIs (W : WalkW U F) (n : Nat) (it : It) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Option (Option Mem) × It → TF F × U → Prop) : Prop :=
  let all := fun i (s : TF F × U) => match s.1.members[i]? with | some m => k (some (some m), .all (i + 1)) s | none => k (none, .done) s
  let walk := fun i (s : TF F × U) => match s.1.members[i]? with
    | some m => k (some (some m), .walk (i + 1)) s
    | none => if s.1.loaded = true then k (none, .done) s else NextIs W n h s fun m s => match m with
      | some m => k (some (some m), .walk (i + 1)) s
      | none => k (none, .done) ({ s.1 with loaded := true }, s.2)
  match it with
  | .done => k (none, .done) s
  | .all i => all i s
  | .walk i => walk i s
  | .start => if s.1.loaded = true then all 0 s else match s.1.first with
    | none => h (.named "AttributeError" (Zf.str (cs "'" ++ s.1.cls ++ cs "' object has no attribute 'firstmember'"))) s
    | some (some _) => NextIs W n h s fun m s => k (some m, .walk 1) s
    | some none => walk 0 s
theorem nextIs_congr {n : Nat} {k k' : Option Mem → TF F × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : NextIs W n h s k ↔ NextIs W n h s k' := by
  have : k = k' := by funext a s; exact propext (H a s)
  rw [this]
theorem iter_iff {n : Nat} {it : It} {k : Option (Option Mem) × It → TF F × U → Prop} : Tries (iterStep W n it s) k h ↔ IterIs W n it h s k := by
  have all : ∀ i (s : TF F × U), Tries (stepAll i s) k h ↔ match s.1.members[i]? with | some m => k (some (some m), .all (i + 1)) s | none => k (none, .done) s := by
    intro i s; unfold stepAll; rw [tries_bind, tries_self]; cases s.1.members[i]? <;> exact tries_pure
  have walk : ∀ i (s : TF F × U), Tries (stepWalk W n i s) k h ↔ match s.1.members[i]? with
    | some m => k (some (some m), .walk (i + 1)) s
    | none => if s.1.loaded = true then k (none, .done) s else NextIs W n h s fun m s => match m with
      | some m => k (some (some m), .walk (i + 1)) s
      | none => k (none, .done) ({ s.1 with loaded := true }, s.2) := by
    intro i s; unfold stepWalk; rw [tries_bind, tries_self]; cases s.1.members[i]? with
    | some m => exact tries_pure
    | none =>
      dsimp only; rw [tries_bind, tries_self, tries_ite, tries_pure, tries_bind, next_iff]
      refine ite_swap' (by simp) (nextIs_congr fun m s => ?_) Iff.rfl
      cases m <;> pushO []
  unfold iterStep IterIs; cases it with
  | done => exact tries_pure
  | all i => exact all i s
  | walk i => exact walk i s
  | start =>
    dsimp only; rw [tries_bind, tries_self, tries_ite]; refine ite_iff (all 0 s) ?_
    rw [tries_bind, tries_self]; rcases s.1.first with _ | _ | m
    · pushO [noAttr, List.append_assoc]; rfl
    · exact walk 0 s
    · dsimp only; rw [tries_bind, next_iff]; exact nextIs_congr fun _ _ => tries_pure
end
end PyLean.TextLibs.Taf
