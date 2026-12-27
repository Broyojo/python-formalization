import PyLean.TextLibs.Ta.Files

/-!
What the methods of `_LowLevelFile`, `_StreamProxy`, `_FileInFile` and `ExFileObject` do, step by step. A step outside may give any value or exception; `k` is what must hold of the result, `h` of an exception.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-! ### `_LowLevelFile` -/

section
variable {U N : Type} (W : OsW U N)
/-- `os.O_BINARY` is added where it is there. -/
def withBin (n : Int) : Int := match W.binary with | some b => Zf.orI n b | none => n
/-- "r" opens to read, "w" to write, made if it is missing and emptied; any other mode is the KeyError of its text before anything is opened. The permissions are 0o666. The object keeps the number and nothing else. -/
def LlInitIs (a : N × T) (s : Llf × U) (R : Sh.Res (Llf × U) PyExc Unit) : Prop :=
  if a.2 = [114] then Out (Err R) (W.openF a.1 (withBin W W.rdonly) 0o666) s fun n s => Ret R () (some n, s.2)
  else if a.2 = [119] then Out (Err R) (W.openF a.1 (withBin W (Zf.orI (Zf.orI W.wronly W.creat) W.trunc)) 0o666) s fun n s => Ret R () (some n, s.2)
  else Err R (.keyError (Zf.str (UnicodeObj.unicodeRepr a.2))) s
/-- With the number of the file the one call of `os`, else the AttributeError and no call -/
def Fd {α : Type} (m : Int → M U α) (s : Llf × U) (R : Sh.Res (Llf × U) PyExc α) : Prop := match s.1 with | some n => Out (Err R) (m n) s (Ret R) | none => Err R noFd s
/-- `write` gives None: the number of bytes that `os.write` has written is dropped, also if it is less than all. -/
def LlWriteIs (b : B) (s : Llf × U) (R : Sh.Res (Llf × U) PyExc Unit) : Prop := match s.1 with | some n => Out (Err R) (W.write n b) s fun _ s => Ret R () s | none => Err R noFd s
theorem llInit_only : Only (LlInitIs W) fun a => llInit W a.1 a.2 := by
  rintro ⟨n, m⟩ s R; rw [run_iff]; unfold LlInitIs llInit withBin
  have e1 : cs "r" = [114] := by decide
  have e2 : cs "w" = [119] := by decide
  pushO [e1, e2]
  by_cases h1 : m = [114]
  · simp only [h1, if_true, Val]; exact Iff.rfl
  · by_cases h2 : m = [119]
    · subst h2; simp only [h1, if_true, if_false, Val]; exact Iff.rfl
    · simp only [h1, h2, if_false, Val]
theorem tries_fd {α : Type} {m : Int → M (Llf × U) α} {s : Llf × U} {k : α → Llf × U → Prop} {h : PyExc → Llf × U → Prop} :
    Tries ((do m (← fd) : M (Llf × U) α) s) k h ↔ match s.1 with | some n => Tries (m n s) k h | none => h noFd s := by
  unfold fd; pushO []; cases s.1 <;> simp only [tries_pure, tries_raise]
theorem llClose_only : Only (fun (_ : Unit) => Fd W.close) fun _ => llClose W := by
  rintro _ ⟨f, s⟩ R; rw [run_iff]; unfold Fd llClose; rw [tries_fd]; cases f <;> simp only [tries_low]
theorem llRead_only : Only (fun n => Fd fun f => W.read f n) (llRead W) := by
  rintro _ ⟨f, s⟩ R; rw [run_iff]; unfold Fd llRead; rw [tries_fd]; cases f <;> simp only [tries_low]
theorem llWrite_only : Only (LlWriteIs W) (llWrite W) := by
  rintro b ⟨f, s⟩ R; rw [run_iff]; unfold LlWriteIs llWrite fd; pushO []; cases f <;> pushO []
end

/-! ### `_StreamProxy` -/

section
variable {U F : Type} (W : FW U F)
def PxInitIs (f : F) (s : U) (R : Sh.Res U PyExc (Prox F)) : Prop := Go (Err R) (W.read f 512) s fun b s => Ret R ⟨f, b, none⟩ s
/-- The first `read` gives the kept bytes, all of them, for any size, and from then on `read` of the object is that of the file. -/
def PxCallIs (n : Int) (s : Prox F × U) (R : Sh.Res (Prox F × U) PyExc B) : Prop := match s.1.over with
  | none => Ret R s.1.buf ({ s.1 with over := some s.1.fileobj }, s.2)
  | some f => Out (Err R) (W.read f n) s (Ret R)
theorem pxInit_only : Only (PxInitIs W) (pxInit W) := by intro f s R; rw [run_iff]; unfold PxInitIs pxInit; pushO []
theorem pxCall_only : Only (PxCallIs W) (pxCall W) := by
  rintro n ⟨⟨f, b, o⟩, s⟩ R; rw [run_iff]; unfold PxCallIs pxCall pxRead; pushO []; cases o <;> pushO []
/-- `close` is one `close` of the file. -/
def PxCloseIs (_ : Unit) (s : Prox F × U) (R : Sh.Res (Prox F × U) PyExc Unit) : Prop := Out (Err R) (W.close s.1.fileobj) s (Ret R)
theorem pxClose_only : Only (PxCloseIs W) fun _ => pxClose W := by
  intro n s R; rw [run_iff]; unfold PxCloseIs pxClose; pushO []
/-- The signatures: gzip with deflate; "BZh", any byte, and the mark of a first block; the old and the new LZMA format; a Zstandard frame. The first that fits decides; anything else, also fewer bytes, is "tar". The object does not change. -/
def TypeSpec (f : B → T) : Prop := (∀ r, f (31 :: 139 :: 8 :: r) = cs "gz") ∧ (∀ x r, f (66 :: 90 :: 104 :: x :: 49 :: 65 :: 89 :: 38 :: 83 :: 89 :: r) = cs "bz2") ∧ (∀ r, f (93 :: 0 :: 0 :: 128 :: r) = cs "xz") ∧ (∀ r, f (253 :: 55 :: 122 :: 88 :: 90 :: r) = cs "xz") ∧
  (∀ r, f (40 :: 181 :: 47 :: 253 :: r) = cs "zst") ∧
  ∀ b, (∀ r, b ≠ 31 :: 139 :: 8 :: r) → (∀ x r, b ≠ 66 :: 90 :: 104 :: x :: 49 :: 65 :: 89 :: 38 :: 83 :: 89 :: r) → (∀ r, b ≠ 93 :: 0 :: 0 :: 128 :: r) → (∀ r, b ≠ 253 :: 55 :: 122 :: 88 :: 90 :: r) → (∀ r, b ≠ 40 :: 181 :: 47 :: 253 :: r) → f b = cs "tar"
theorem pre_iff {p b : B} : p.isPrefixOf b = true ↔ ∃ r, b = p ++ r := by rw [List.isPrefixOf_iff_prefix]; exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
theorem bz_iff {b : B} : (b.take 3 = [66, 90, 104] ∧ (b.drop 4).take 6 = [49, 65, 89, 38, 83, 89]) ↔ ∃ x r, b = 66 :: 90 :: 104 :: x :: 49 :: 65 :: 89 :: 38 :: 83 :: 89 :: r := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, r⟩⟩⟩⟩ <;> simp at h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨x, r.drop 6, by have := List.take_append_drop 6 r; rw [h2] at this; simpa using this.symm⟩
  · rintro ⟨x, r, rfl⟩; simp
theorem type_spec : TypeSpec compType := by
  refine ⟨fun r => ?_, fun x r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun b h1 h2 h3 h4 h5 => ?_⟩
  · simp [compType]
  · simp [compType]
  · simp [compType]
  · simp [compType]
  · simp [compType]
  · unfold compType
    rw [if_neg fun h => (pre_iff.1 h).elim h1, if_neg fun h => (bz_iff.1 h).elim fun x h => h.elim (h2 x), if_neg fun h => h.elim (fun h => (pre_iff.1 h).elim h3) fun h => (pre_iff.1 h).elim h4, if_neg fun h => (pre_iff.1 h).elim h5]
theorem pxType_eq (s : Prox F × U) : pxType s = (.ok (compType s.1.buf), s) := rfl
end

/-! ### `_FileInFile`: the map -/

def endOf (l : List (Int × Int)) : Int := match l.getLast? with | some (o, n) => o + n | none => 0
def total (l : List (Int × Int)) : Int := (l.map (·.2)).sum
/-- The block of `blockinfo` at `i`: a hole before it if it begins behind the end of the block before, and the data, which stand in the archive behind those of all blocks before -/
def blockAt (offset : Int) (l : List (Int × Int)) (i : Nat) : List Blk := match l[i]? with
  | none => []
  | some (o, n) => (if o > endOf (l.take i) then [⟨false, endOf (l.take i), o, none⟩] else []) ++ [⟨true, o, o + n, some (offset + total (l.take i))⟩]
/-- The attributes: the arguments; position 0, not closed, index 0. The map is the blocks in their order, one with all data if none are given, and a hole behind the last if that ends before the size. -/
def InitSpec {F N : Type} (f : F → Int → Int → N → Option (List (Int × Int)) → Fif F N) : Prop := ∀ (x : F) (offset size : Int) (name : N) (bi : Option (List (Int × Int))),
  ∃ m, f x offset size name bi = ⟨x, offset, size, 0, name, false, 0, m⟩ ∧ ∀ l, l = bi.getD [(0, size)] → m = (List.range l.length).flatMap (blockAt offset l) ++ if endOf l < size then [⟨false, endOf l, size, none⟩] else []
theorem mapGo_acc (size : Int) : ∀ l a r m, mapGo size l a r m = m ++ mapGo size l a r []
  | [], a, r, m => by unfold mapGo; split <;> simp
  | (o, n) :: l, a, r, m => by
    unfold mapGo; dsimp only
    rw [mapGo_acc size l _ _ (_ ++ [_]), mapGo_acc size l _ _ ((if o > a then [] ++ _ else []) ++ [_])]
    split <;> simp
theorem mapGo_eq (offset size : Int) (l : List (Int × Int)) : ∀ (s p : List (Int × Int)), l = p ++ s →
    mapGo size s (endOf p) (offset + total p) [] = ((List.range s.length).map (p.length + ·)).flatMap (blockAt offset l) ++ if endOf l < size then [⟨false, endOf l, size, none⟩] else []
  | [], p, h => by simp at h; subst h; unfold mapGo; split <;> simp
  | (o, n) :: s, p, h => by
    have ih := mapGo_eq offset size l s (p ++ [(o, n)]) (by simp [h])
    have e1 : endOf (p ++ [(o, n)]) = o + n := by simp [endOf]
    have e2 : offset + total (p ++ [(o, n)]) = offset + total p + n := by simp [total, Int.add_assoc]
    rw [e1, e2] at ih
    have hb : blockAt offset l p.length = (if o > endOf p then [⟨false, endOf p, o, none⟩] else []) ++ [⟨true, o, o + n, some (offset + total p)⟩] := by
      unfold blockAt; subst h; simp
    unfold mapGo; dsimp only
    rw [mapGo_acc, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map, Nat.add_zero, hb]
    have : (fun x => (p ++ [(o, n)]).length + x) = (fun x => p.length + x) ∘ Nat.succ := by funext x; simp; omega
    rw [this]; split <;> simp
theorem init_spec {F N : Type} : InitSpec (F := F) (N := N) fifInit := by
  intro x offset size name bi
  refine ⟨_, rfl, ?_⟩
  rintro l rfl
  have := mapGo_eq offset size (bi.getD [(0, size)]) _ [] rfl
  simp only [endOf, total, List.getLast?_nil, List.map_nil, List.sum_nil, Int.add_zero, List.length_nil, Nat.zero_add, List.map_id'] at this
  exact this

/-! ### `_FileInFile`: reading -/

def Blk.has (b : Blk) (p : Int) : Prop := b.start ≤ p ∧ p < b.stop
instance (b : Blk) (p : Int) : Decidable (b.has p) := inferInstanceAs (Decidable (_ ∧ _))
def hasAt (m : List Blk) (p : Int) (j : Nat) : Bool := match m[j]? with | some b => decide (b.has p) | none => false
/-- The first place whose block has the position, from `i` on and behind the end from 0 on, each once -/
def seekBlk (m : List Blk) (i : Nat) (p : Int) : Option Nat := ((List.range m.length).map fun k => (i + k) % m.length).find? (hasAt m p)
section
variable {U F N : Type} (W : SW U F)
/-- One pass: nothing left ends the loop. Else an index at or behind the end of the map is the IndexError (a map without blocks). The block is the first with the position from the index on, which moves there; if there is none the loop never ends (`modelFuel`; the law below shows that this cannot be for an object that `__init__` has made). Of the block as much is taken as is left of it, or less:
of data by one `seek` and one `read` of the file, where more or fewer bytes are a ReadError; of a hole as zeros. The position goes on by that. -/
def PassIs (h : PyExc → Fif F N × U → Prop) (v : Int × B) (s : Fif F N × U) (k : (Int × B) ⊕ B → Fif F N × U → Prop) : Prop :=
  if v.1 ≤ 0 then k (.inr v.2) s
  else if s.1.map.length ≤ s.1.index then h (.indexError "list index out of range") s
  else match seekBlk s.1.map s.1.index s.1.position with
    | none => h .modelFuel s
    | some j => match s.1.map[j]? with
      | none => False
      | some b =>
        let n := min v.1 (b.stop - s.1.position)
        let s := ({ s.1 with index := j }, s.2)
        let on := fun d (s : Fif F N × U) => k (.inl (v.1 - n, v.2 ++ d)) ({ s.1 with position := s.1.position + n }, s.2)
        if b.data = true then Out h (W.seek s.1.fileobj (b.at_.getD 0 + (s.1.position - b.start))) s fun _ s => Out h (W.read s.1.fileobj n) s fun d s => if (d.length : Int) = n then on d s else h (.named "ReadError" "unexpected end of data") s
        else on (List.replicate n.toNat 0) s
/-- `read`: the size is what is left up to the end, or the argument if that is less, also a negative one; then pass after pass, each of which takes at least one byte or ends. -/
def ReadIs (size : Option Int) (s : Fif F N × U) (k : B → Fif F N × U → Prop) (h : PyExc → Fif F N × U → Prop) : Prop :=
  let n := match size with | none => s.1.size - s.1.position | some n => min n (s.1.size - s.1.position)
  Loop h (PassIs W h) (n.toNat + 1) (n, []) s k
theorem find_run {k : Blk → Fif F N × U → Prop} {h : PyExc → Fif F N × U → Prop} : ∀ (n : Nat) (s : Fif F N × U), s.1.index < s.1.map.length →
    (Tries (fifFind n s) k h ↔ match ((List.range n).map fun k => (s.1.index + k) % s.1.map.length).find? (hasAt s.1.map s.1.position) with
      | some j => (match s.1.map[j]? with | none => False | some b => k b ({ s.1 with index := j }, s.2))
      | none => h .modelFuel ({ s.1 with index := (s.1.index + n) % s.1.map.length }, s.2))
  | 0, s, hi => by
    unfold fifFind; simp only [tries_raise, List.range_zero, List.map_nil, List.find?_nil, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | n + 1, s, hi => by
    unfold fifFind
    have hb : s.1.map[s.1.index]? = some s.1.map[s.1.index] := List.getElem?_eq_getElem hi
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, Nat.mod_eq_of_lt hi, List.find?_cons]
    pushO []
    simp only [hb]
    pushO []
    by_cases hp : s.1.map[s.1.index].start ≤ s.1.position ∧ s.1.position < s.1.map[s.1.index].stop
    · have : hasAt s.1.map s.1.position s.1.index = true := by unfold hasAt; rw [hb]; exact decide_eq_true hp
      rw [if_pos hp, this]; simp only [hb]
    · have : hasAt s.1.map s.1.position s.1.index = false := by unfold hasAt; rw [hb]; exact decide_eq_false hp
      rw [if_neg hp, this]; dsimp only
      have e : ((fun k => (s.1.index + k) % s.1.map.length) ∘ Nat.succ) = fun k => ((s.1.index + 1) % s.1.map.length + k) % s.1.map.length := by
        funext k; simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      have e2 : (s.1.index + (n + 1)) % s.1.map.length = ((s.1.index + 1) % s.1.map.length + n) % s.1.map.length := by rw [Nat.mod_add_mod]; congr 1; omega
      rw [e, e2]
      by_cases hl : s.1.index + 1 = s.1.map.length
      · have h0 : (s.1.index + 1) % s.1.map.length = 0 := by rw [hl, Nat.mod_self]
        rw [if_pos hl, h0]; exact find_run n ({ s.1 with index := 0 }, s.2) (by show 0 < s.1.map.length; omega)
      · have h0 : (s.1.index + 1) % s.1.map.length = s.1.index + 1 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg hl, h0]; exact find_run n ({ s.1 with index := s.1.index + 1 }, s.2) (by show s.1.index + 1 < s.1.map.length; omega)
theorem find_out {k : Blk → Fif F N × U → Prop} {h : PyExc → Fif F N × U → Prop} (n : Nat) (s : Fif F N × U) (hi : s.1.map.length ≤ s.1.index) : Tries (fifFind (n + 1) s) k h ↔ h (.indexError "list index out of range") s := by
  unfold fifFind; pushO []; simp only [List.getElem?_eq_none hi]; pushO []; rfl
theorem pass_iff (h : PyExc → Fif F N × U → Prop) (v : Int × B) (s : Fif F N × U) (k : (Int × B) ⊕ B → Fif F N × U → Prop) : PassIs W h v s k ↔ Tries (fifPass W v s) k h := by
  unfold PassIs fifPass; rw [tries_ite]; refine ite_iff ?_ ?_
  · pushO []
  · rw [tries_bind, tries_self, tries_bind]
    by_cases hi : s.1.map.length ≤ s.1.index
    · rw [if_pos hi, show max 1 s.1.map.length = (max 1 s.1.map.length - 1) + 1 by omega, find_out _ _ hi]
    · rw [if_neg hi, show max 1 s.1.map.length = s.1.map.length by omega, find_run _ _ (by omega)]
      unfold seekBlk
      rcases List.find? (hasAt s.1.map s.1.position) _ with _ | j
      · dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · dsimp only; rcases s.1.map[j]? with _ | b
        · rfl
        · dsimp only; pushO []
          refine ite_iff ?_ Iff.rfl
          refine tries_congr (fun _ _ => tries_congr (fun d _ => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
          by_cases hd : (d.length : Int) = min v.1 (b.stop - s.1.position)
          · rw [if_pos hd, if_neg (by simpa using hd)]
          · rw [if_neg hd, if_pos hd]; rfl
theorem read_iff (size : Option Int) (s : Fif F N × U) (k : B → Fif F N × U → Prop) (h : PyExc → Fif F N × U → Prop) : ReadIs W size s k h ↔ Tries (fifRead W size s) k h := by
  unfold ReadIs fifRead; rw [tries_bind, tries_self]; exact loop_iff (pass_iff W h) _ _ _ _
theorem read_only : Only (fun size s R => ReadIs (N := N) W size s (Ret R) (Err R)) (fifRead W) := by
  intro size s R; rw [run_iff]; exact read_iff W _ _ _ _
/-- `readinto`: `read` of the length of the buffer; its bytes stand at the front of the buffer and the rest of it stays; the number of them is the result. -/
theorem into_only : Only (fun (b : B) s R => ReadIs (N := N) W (some b.length) s (fun d => Ret R ((d.length : Int), d ++ b.drop d.length)) (Err R)) (fifInto W) := by
  intro b s R; rw [run_iff]; refine (read_iff W _ _ _ _).trans ?_; unfold fifInto; pushO []
/-- The simple methods. `seek` goes to the place from the start (0), from here (1) or from the end (2), but not before 0 and not behind the size, and gives where it is then; another number is the ValueError and nothing changes. -/
def SeekIs (a : Int × Int) (s : Fif F N × U) (R : Sh.Res (Fif F N × U) PyExc Int) : Prop :=
  let to := fun p => Ret R p ({ s.1 with position := p }, s.2)
  if a.2 = 0 then to (min (max a.1 0) s.1.size)
  else if a.2 = 1 then to (if a.1 < 0 then max (s.1.position + a.1) 0 else min (s.1.position + a.1) s.1.size)
  else if a.2 = 2 then to (max (min (s.1.size + a.1) s.1.size) 0)
  else Err R (.valueError "Invalid argument") s
theorem seek_only : Only (SeekIs (U := U) (F := F) (N := N)) fun a => fifSeek a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold SeekIs fifSeek; pushO []
  by_cases h0 : a.2 = 0
  · simp only [h0, if_true]
  · by_cases h1 : a.2 = 1
    · by_cases hn : a.1 < 0 <;> simp [h1, hn]
    · by_cases h2 : a.2 = 2 <;> simp [h0, h1, h2]
/-- `tell` gives the position, `seekable` asks the file, `close` only sets `closed`; `flush` gives None, `mode` "rb", `readable` True and `writable` False, whatever the object is, and change nothing. -/
def SimpleSpec (tell : FM U F N Int) (seekable : FM U F N Bool) (close flush : FM U F N Unit) (mode : FM U F N T) (readable writable : FM U F N Bool) : Prop := ∀ s : Fif F N × U,
  tell s = (.ok s.1.position, s) ∧ (∀ R, seekable s = R ↔ Out (Err R) (W.seekable s.1.fileobj) s (Ret R)) ∧ close s = (.ok (), ({ s.1 with closed := true }, s.2)) ∧
  flush s = (.ok (), s) ∧ mode s = (.ok [114, 98], s) ∧ readable s = (.ok true, s) ∧ writable s = (.ok false, s)
theorem simple_spec : SimpleSpec W (N := N) fifTell (fifSeekable W) fifClose fifFlush fifMode fifReadable fifWritable := by
  intro s; refine ⟨rfl, fun R => ?_, rfl, rfl, rfl, rfl, rfl⟩
  have : fifSeekable W s = R ↔ R = fifSeekable W s := ⟨Eq.symm, Eq.symm⟩
  rw [this, run_iff]; unfold fifSeekable; pushO []
end

/-! ### `ExFileObject` and the errors -/

/-- The one step is `io.BufferedReader.__init__` with a `_FileInFile` of these five. -/
def ExSpec (f : ∀ {U F N : Type}, (Fif F N → M U Unit) → F → Int → Int → N → Option (List (Int × Int)) → M U Unit) : Prop := ∀ (U F N : Type) (b : Fif F N → M U Unit) (x : F) (offset size : Int) (name : N) (sparse : Option (List (Int × Int))) (s : U),
  f b x offset size name sparse s = b (fifInit x offset size name sparse) s
theorem ex_spec : ExSpec exInit := fun _ _ _ _ _ _ _ _ _ _ => rfl
/-- The class, the attribute `tarinfo`, `_path` where there is one, and the text, in which the names are written as `repr` writes them -/
def ErrSpec (e1 e2 e3 : ∀ {I : Type}, I → T → FErr I) (e4 e5 e6 : ∀ {I : Type}, I → T → T → FErr I) : Prop := ∀ (I : Type) (i : I) (name path : T), let n := UnicodeObj.unicodeRepr name; let p := UnicodeObj.unicodeRepr path
  e1 i name = ⟨"AbsolutePathError", i, none, cs "member " ++ n ++ cs " has an absolute path"⟩ ∧ e2 i name = ⟨"SpecialFileError", i, none, n ++ cs " is a special file"⟩ ∧ e3 i name = ⟨"AbsoluteLinkError", i, none, n ++ cs " is a link to an absolute path"⟩ ∧
  e4 i name path = ⟨"OutsideDestinationError", i, some path, n ++ cs " would be extracted to " ++ p ++ cs ", which is outside the destination"⟩ ∧
  e5 i name path = ⟨"LinkOutsideDestinationError", i, some path, n ++ cs " would link to " ++ p ++ cs ", which is outside the destination"⟩ ∧
  e6 i name path = ⟨"LinkFallbackError", i, some path, cs "link " ++ n ++ cs " would be extracted as a copy of " ++ p ++ cs ", which was rejected"⟩
theorem err_spec : ErrSpec absPathErr specialErr absLinkErr outsideErr linkOutErr fallbackErr := by
  intro I i name path
  have e1 : cs ", which is outside the destination" = cs ", " ++ cs "which is outside the destination" := by decide
  have e2 : cs " would be extracted as a copy of " = cs " would be extracted as a " ++ cs "copy of " := by decide
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold outsideErr; rw [e1]; simp only [List.append_assoc]
  · unfold linkOutErr; rw [e1]; simp only [List.append_assoc]
  · unfold fallbackErr; rw [e2]; simp only [List.append_assoc]
end PyLean.TextLibs.Ta
