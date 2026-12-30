import PyLean.TextLibs.Sm.Laws
import PyLean.TextLibs.Ha.Rows

/-! Wrong functions for the rows of ShareableList: each fails its law, on a small list. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- ShareableList([5, None, "ab", True]) with the name n -/
def cA : List Cell := [⟨.int, 0, le8 5⟩, ⟨.none, 3, List.replicate 8 0⟩, ⟨.s 8, 1, cs "ab" ++ List.replicate 6 0⟩, ⟨.bool, 0, List.replicate 7 0 ++ [1]⟩]
def lA : SL := ⟨4, ends 0 cA, ⟨.str (cs "n"), some (bytesOf cA [])⟩⟩
def lC : SL := { lA with shm.buf := none }
def lE : SL := ⟨0, [0], ⟨.str (cs "n"), some (bytesOf [] [])⟩⟩
theorem hE : Holds lE [] := ⟨rfl, rfl, ⟨[], rfl⟩, fun _ h => (by cases h), by decide +kernel⟩
theorem hA : Holds lA cA := by
  refine ⟨rfl, rfl, ⟨[], rfl⟩, fun x hx => ?_, by decide +kernel⟩
  simp only [cA, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun n q => (by first | (cases q; rfl) | (cases q)), by decide +kernel⟩
theorem hC : Shut lC 4 := ⟨rfl, rfl, rfl⟩
def vsA : List V := [.int 5, .none, .str (cs "ab"), .bool true]
theorem rA : Reads lA vsA := ⟨cA, hA, by decide +kernel⟩

/-! ### Reading -/
theorem getItem_wrong1 : ¬Gets (fun l p => match p with | .num i => if i < 0 then .error (indexX "index out of range") else getItem l p | p => getItem l p) := fun h => absurd ((h.item lA cA hA 0 (by decide)).2) (by decide +kernel)
/-- The bytes of None as they are: the back transform is left out. -/
theorem getItem_wrong2 : ¬Gets (fun l p => (getItem l p).map fun v => if v = .none then .bool false else v) := fun h => absurd ((h.item lA cA hA 1 (by decide)).1) (by decide +kernel)
theorem getItem_wrong3 : ¬Gets (fun l p => match p with | .num i => if (l.len : Int) ≤ i then .error (indexX "list index out of range") else getItem l p | p => getItem l p) := fun h => absurd (h.out lA cA 4 hA (.inl (by decide))) (by decide +kernel)
/-- A float is cut to an int. -/
theorem getItem_wrong4 : ¬Gets (fun l p => match p with | .flt _ _ => getItem l (.num 1) | p => getItem l p) := fun h => absurd (h.flt lA (cs "float")).1 (by decide +kernel)
/-- The name of the type is not cut. -/
theorem getItem_wrong5 : ¬Gets (fun l p => match p with | .other k => .error (typeX (cs "'>=' not supported between instances of '" ++ (k ++ cs "' and 'int'"))) | p => getItem l p) := fun h => absurd (h.other lA (List.replicate 101 97)) (by decide +kernel)
/-- A closed block is looked at before the position. -/
theorem getItem_wrong6 : ¬Gets (fun l p => match p with | .num _ => if l.shm.buf = none then .error closedR else getItem l p | p => getItem l p) := fun h => absurd (h.shutOut lC 4 4 hC (.inl (by decide))) (by decide +kernel)
/-- `>` in the place of `>=` -/
theorem getFmt_wrong1 : ¬GetsFmt (fun l p => if p = l.len then .ok [] else getFmt l p) := fun h => absurd (h.out lA cA 4 hA (by decide)) (by decide +kernel)
/-- With the NULs behind it -/
theorem getFmt_wrong2 : ¬GetsFmt (fun l p => (getFmt l p).map (padTo 8)) := fun h => absurd (h.item lA cA hA 0 (by decide)).1 (by decide +kernel)
theorem getFmt_wrong3 : ¬GetsFmt (fun l p => if p < 0 then .error (indexX "Requested position out of range.") else getFmt l p) := fun h => absurd (h.item lA cA hA 0 (by decide)).2 (by decide +kernel)
/-- The bytes of a text are not decoded. -/
theorem getBack_wrong1 : ¬GetsBack (fun l p v => match getBack l p with | .ok 1 => backTo 2 v | .ok c => backTo c v | .error e => .error e) := fun h =>
  absurd (h.str lA cA 2 _ (cs "ab") 6 hA rfl rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
/-- None as the value that was read -/
theorem getBack_wrong2 : ¬GetsBack (fun l p v => match getBack l p with | .ok 3 => .ok v | .ok c => backTo c v | .error e => .error e) := fun h => absurd (h.none lA cA 1 _ (.bool false) hA rfl rfl) (by decide +kernel)
theorem getBack_wrong3 : ¬GetsBack (fun l p v => if (l.len : Int) ≤ p then .ok v else backFn l p v) := fun h => absurd (h.out lA cA 4 .none hA (by decide)) (by decide +kernel)
/-- A text is taken for its bytes. -/
theorem getBack_wrong4 : ¬GetsBack (fun l p v => match v with | .str t => backFn l p (bytesV t) | v => backFn l p v) := fun h => absurd (h.text lA cA 2 _ (cs "ab") hA rfl (.inl rfl)) (by decide +kernel)
/-- A text has no rstrip(). -/
theorem getBack_wrong5 : ¬GetsBack (fun l p v => match backFn l p v, v with | .error e, .str _ => .error (builtinX "AttributeError" [] (e.text.take 0 ++ cs "'str' object has no attribute 'rstrip'")) | r, _ => r) := fun h => absurd (h.text lA cA 2 _ (cs "ab") hA rfl (.inl rfl)) (by decide +kernel)

/-! ### Writing -/
theorem puts_read {g l c k i v r f val} (h : Puts g l c k i v r f val) (hk : k < c.length) : (g l (.num i) v).1 = r ∧ getItem (g l (.num i) v).2 (.num k) = val ∧ getFmt (g l (.num i) v).2 k = .ok f.text := by
  obtain ⟨l', y, e, _, hh, hf, _, hr⟩ := h
  have q : k < (c.set k y).length := by simpa using hk
  have a := ((getItem_holds hh).1 k q).1
  have b := (getFmt_gets.item l' _ hh k q).1
  rw [List.getElem_set_self] at a b
  rw [e]; exact ⟨rfl, a.trans hr, by dsimp only; rw [b, ← hf]; cases y.f <;> rfl⟩
/-- A text that is too long is cut. -/
theorem setItem_wrong1 : ¬SetsAll (fun l p v => match setItem l p v with | (.error e, l) => if e.is "ValueError" = true then (.ok (), l) else (.error e, l) | r => r) := fun h =>
  absurd ((h.item lA cA 0 _ ⟨bytesV (List.replicate 9 97), none⟩ hA rfl (by decide)).1.long (List.replicate 9 97) (.inl rfl) (by decide)) (by decide +kernel)
/-- The range of an int is looked at before the item is written over. -/
theorem setItem_wrong2 : ¬SetsAll (fun l p v => match setItem l p v with | (.error e, l') => if e.is "error" = true then (.error e, l) else (.error e, l') | r => r) := fun h =>
  absurd (puts_read ((h.item lA cA 0 _ ⟨.int (2 ^ 70), none⟩ hA rfl (by decide)).1.wide (2 ^ 70) rfl (by decide)) (by decide)).2.1 (by decide +kernel)
/-- The name of the type is not cut. -/
theorem setItem_wrong7 : ¬SetsAll (fun l p v => match p with | .other k => (.error (typeX (cs "'>=' not supported between instances of '" ++ (k ++ cs "' and 'int'"))), l) | p => setItem l p v) := fun h => absurd (h.other lA (List.replicate 101 97) ⟨.none, none⟩) (by decide +kernel)
/-- An object of a subclass is stored as one of the class. -/
theorem setItem_wrong3 : ¬SetsAll (fun l p v => setItem l p ⟨v.v, none⟩) := fun h =>
  absurd ((h.item lA cA 0 _ ⟨.int 1, some (cs "<enum 'Color'>")⟩ hA rfl (by decide)).1.other rfl rfl) (by decide +kernel)
/-- The text of the IndexError is that of a read. -/
theorem setItem_wrong4 : ¬SetsAll (fun l p v => match setItem l p v with | (.error e, l) => if e.is "IndexError" = true then (.error (indexX "index out of range"), l) else (.error e, l) | r => r) := fun h =>
  absurd (h.out lA cA 4 ⟨.none, none⟩ hA (.inl (by decide))) (by decide +kernel)
/-- The format is not changed, so None stays what a read gives. -/
theorem setItem_wrong5 : ¬SetsAll (fun l p v => match p with | .num i => (match packInto l.shm.buf (dataStart l + 8 * within l i) .int v.v with | (r, b) => (r, { l with shm.buf := b })) | p => setItem l p v) := fun h =>
  absurd (puts_read ((h.item lA cA 1 _ ⟨.int 7, none⟩ hA rfl (by decide)).1.int 7 rfl (by decide)) (by decide)).2.1 (by decide +kernel)
/-- A format of the length of the new text -/
theorem setItem_wrong6 : ¬SetsAll (fun l p v => match setItem l p v, p, v.v with | (.ok _, l), .num i, .str t => setFmt l (within l i) (Fmt.text (.s t.length)) v | r, _, _ => r) := fun h =>
  absurd (puts_read ((h.item lA cA 0 _ ⟨.str (cs "xyz"), none⟩ hA rfl (by decide)).1.str (cs "xyz") (cs "xyz") rfl (by decide +kernel) (by decide)) (by decide)).2.2 (by decide +kernel)
/-- The outcome of SetsFmt.item on the list, by what a read of the parts gives -/
theorem setsFmt_read {g} (h : SetsFmt g) : (g lA 0 (Fmt.text .none) ⟨.none, none⟩).1 = .ok () ∧ getFmt (g lA 0 (Fmt.text .none) ⟨.none, none⟩).2 0 = .ok (cs "xxxxxx?x") ∧ getItem (g lA 0 (Fmt.text .none) ⟨.none, none⟩).2 (.num 0) = .ok .none := by
  obtain ⟨l', e, _, hh⟩ := h.item lA cA 0 _ .none ⟨.none, none⟩ hA rfl (by decide) nofun 3 (by rintro ⟨t, q⟩; cases q) (by rintro ⟨t, q⟩; cases q) (fun _ => rfl) (fun _ _ q => absurd rfl q)
  rw [show ((0 : Nat) : Int) = 0 from rfl] at e; rw [e]
  exact ⟨rfl, (getFmt_gets.item l' _ hh 0 (by decide)).1, ((getItem_holds hh).1 0 (by decide)).1.trans (by decide +kernel)⟩
/-- The key of the back transform stays. -/
theorem setFmt_wrong1 : ¬SetsFmt (fun l p t _ => setFmt l p t ⟨.int 0, none⟩) := fun h => absurd (setsFmt_read h).2.2 (by decide +kernel)
/-- The format stays. -/
theorem setFmt_wrong2 : ¬SetsFmt (fun l p _ v => match writeAt l.shm.buf (codesAt l + p) [codeOf v] with | .ok b => (.ok (), { l with shm.buf := some b }) | .error e => (.error e, l)) := fun h => absurd (setsFmt_read h).2.1 (by decide +kernel)
theorem setFmt_wrong3 : ¬SetsFmt (fun l p t v => if (l.len : Int) ≤ p then (.ok (), l) else setFmt l p t v) := fun h => absurd (h.out lA cA 4 [] ⟨.none, none⟩ hA (by decide)) (by decide +kernel)
theorem code_wrong1 : ¬Coded (fun v => if v.sub.isSome = true then 0 else codeOf v) := fun h => absurd (h.str [] (some [])) (by decide +kernel)
theorem code_wrong2 : ¬Coded (fun v => if v.v = .none then 0 else codeOf v) := fun h => absurd (h.none none) (by decide +kernel)
theorem code_wrong3 : ¬Coded (fun v => if (lenOf v.v).isSome = true then 1 else codeOf v) := fun h => absurd (h.bytes [97] none) (by decide +kernel)

/-! ### All items -/
/-- Only a value of the same kind is equal: True is not 1. -/
theorem countL_wrong1 : ¬Counts (fun l v => match items l with | (_, some e) => .error e | (r, none) => .ok (r.countP fun x => decide (v = x))) := fun h => absurd (h.all lA vsA (.int 1) rA) (by decide +kernel)
theorem countL_wrong2 : ¬Counts (fun l v => (countL l v).map (min 0)) := fun h => absurd (h.all lA vsA (.int 5) rA) (by decide +kernel)
/-- An exception of a read ends the count without a word. -/
theorem countL_wrong3 : ¬Counts (fun l v => .ok ((items l).1.countP (same v))) := fun h => absurd (h.shut lC 4 .none hC) (by decide +kernel)
def lD : SL := { lE with shm.buf := none }
theorem hD : Shut lD 0 := ⟨rfl, rfl, rfl⟩
/-- A closed list is refused, also an empty one. -/
theorem indexL_wrong4 : ¬Finds (fun l v => if l.shm.buf = none then .error closedR else indexL l v) := fun h => absurd (h.shut lD 0 (.int 1) hD) (by decide +kernel)
theorem indexL_wrong1 : ¬Finds (fun l v => .ok (((items l).1.findIdx? (same v)).getD 0)) := fun h => absurd (h.absent lA vsA (.int 9) rA (by decide +kernel)) (by decide +kernel)
/-- From 1 on -/
theorem indexL_wrong2 : ¬Finds (fun l v => (indexL l v).map (· + 1)) := fun h => absurd (h.first lA [] (.int 5) [.none, .str (cs "ab"), .bool true] (.int 5) (.inl rA) nofun (by decide +kernel)) (by decide +kernel)
/-- The text of list.index() -/
theorem indexL_wrong3 : ¬Finds (fun l v => match indexL l v with | .error e => if e.is "ValueError" = true then .error (Dt.valueX (cs "list.index(x): x not in list")) else .error e | r => r) := fun h => absurd (h.absent lA vsA (.int 9) rA (by decide +kernel)) (by decide +kernel)
/-- The name of the class of the module, for a subclass too -/
theorem reprL_wrong1 : ¬Shows (fun _ l => reprL (cs "ShareableList") l) := fun h => absurd (h.all (cs "Mine") lA vsA rA) (by decide +kernel)
/-- The name without its quotes -/
theorem reprL_wrong2 : ¬Shows (fun k l => match items l with | (_, some e) => .error e | (r, none) => .ok (k ++ (cs "([" ++ (commaed (r.map reprI) ++ (cs "], name=" ++ ((match l.shm.name with | .str t => t | _ => []) ++ cs ")")))))) := fun h => absurd (h.all [] lA vsA rA) (by decide +kernel)
/-- The TypeError of len() goes on. -/
theorem reprL_wrong3 : ¬Shows (fun k l => match lenL l.shm.buf with | .error e => .error e | .ok _ => reprL k l) := fun h => absurd (h.shut [] { lE with shm.buf := none } 0 ⟨rfl, rfl, rfl⟩) (by decide +kernel)
theorem formatL_wrong4 : ¬Formats (fun l => if l.shm.buf = none then .error closedR else formatL l) := fun h => absurd ((h.shut lD 0 hD).1 rfl) (by decide +kernel)
theorem formatL_wrong1 : ¬Formats (fun l => .ok (fmtInfo l)) := fun h => absurd (h.all lA cA hA) (by decide +kernel)
theorem formatL_wrong2 : ¬Formats (fun l => (formatL l).map fun t => sizeInfo l ++ t) := fun h => absurd (h.all lA cA hA) (by decide +kernel)
/-- The last item is left out. -/
theorem formatL_wrong3 : ¬Formats (fun l => formatFrom l (l.len - 1) 0) := fun h => absurd (h.all lA cA hA) (by decide +kernel)
theorem reduceL_wrong1 : ¬Reduces (fun _ l => reduceL (cs "ShareableList") l) := fun h => absurd (h.what (cs "Mine") lA) (by decide +kernel)
theorem reduceL_wrong2 : ¬Reduces (fun k _ => { cls := k, name := .none }) := fun h => absurd (h.what [] lA) (by decide +kernel)
/-- The name by its position, where the sequence stands -/
theorem reduceL_wrong3 : ¬Reduces (fun k l => { cls := k, name := l.shm.name, args := [l.shm.name] }) := fun h => absurd (h.what [] lA) (by decide +kernel)
theorem lenL_wrong1 : ¬Lens (fun b => match b with | none => .ok 0 | b => lenL b) := fun h => absurd h.shut (by decide +kernel)
theorem lenL_wrong2 : ¬Lens (fun b => match readAt b 0 8 with | .ok d => .ok (de8 d).toNat | .error e => .error e) := fun h => absurd (h.other (-1) [] (by decide)) (by decide +kernel)
/-- The second number of the block -/
theorem lenL_wrong3 : ¬Lens (fun b => match readAt b 8 8 with | .ok d => .ok (de8 d).toNat | .error e => .error e) := fun h => absurd (h.all lA cA hA) (by decide +kernel)

/-! ### The layout -/
theorem sizeInfo_wrong1 : ¬Layouts (fun l => List.replicate l.len 113) fmtInfo codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.size lA 4 rfl) (by decide +kernel)
theorem sizeInfo_wrong2 : ¬Layouts (fun l => List.replicate (l.len + 2) 113) fmtInfo codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.size lA 4 rfl) (by decide +kernel)
theorem sizeInfo_wrong3 : ¬Layouts (fun l => List.replicate (l.len + 1) 105) fmtInfo codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.size lA 4 rfl) (by decide +kernel)
theorem fmtInfo_wrong1 : ¬Layouts sizeInfo (fun l => List.replicate l.len 115) codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.fmt lA 4 rfl) (by decide +kernel)
theorem fmtInfo_wrong2 : ¬Layouts sizeInfo (fun l => (List.replicate (l.len + 1) (cs "8s")).flatten) codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.fmt lA 4 rfl) (by decide +kernel)
theorem fmtInfo_wrong3 : ¬Layouts sizeInfo (fun l => Bd.num (8 * l.len) ++ cs "s") codeInfo dataStart fmtsAt codesAt := fun h => absurd (h.fmt lA 4 rfl) (by decide +kernel)
theorem codeInfo_wrong1 : ¬Layouts sizeInfo fmtInfo (fun l => List.replicate l.len 113) dataStart fmtsAt codesAt := fun h => absurd (h.code lA 4 rfl) (by decide +kernel)
theorem codeInfo_wrong2 : ¬Layouts sizeInfo fmtInfo (fun l => List.replicate (l.len + 1) 98) dataStart fmtsAt codesAt := fun h => absurd (h.code lA 4 rfl) (by decide +kernel)
theorem codeInfo_wrong3 : ¬Layouts sizeInfo fmtInfo (fun _ => cs "b") dataStart fmtsAt codesAt := fun h => absurd (h.code lA 4 rfl) (by decide +kernel)
theorem dataStart_wrong1 : ¬Layouts sizeInfo fmtInfo codeInfo (fun l => (l.len + 1) * 8) fmtsAt codesAt := fun h => absurd (h.start lA 4 rfl) (by decide +kernel)
theorem dataStart_wrong2 : ¬Layouts sizeInfo fmtInfo codeInfo (fun l => l.len + 2 * 8) fmtsAt codesAt := fun h => absurd (h.start lA 4 rfl) (by decide +kernel)
theorem dataStart_wrong3 : ¬Layouts sizeInfo fmtInfo codeInfo (fun l => (l.len + 2) * 4) fmtsAt codesAt := fun h => absurd (h.start lA 4 rfl) (by decide +kernel)
/-- From the start of the data and not of the block -/
theorem fmtsAt_wrong1 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart (fun l => (pick l.offs (-1)).getD 0) codesAt := fun h => absurd (h.packs lA cA rfl rfl) (by decide +kernel)
theorem fmtsAt_wrong2 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart (fun l => dataStart l + (pick l.offs (-2)).getD 0) codesAt := fun h => absurd (h.packs lA cA rfl rfl) (by decide +kernel)
theorem fmtsAt_wrong3 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart (fun l => dataStart l + (pick l.offs 0).getD 0) codesAt := fun h => absurd (h.packs lA cA rfl rfl) (by decide +kernel)
theorem codesAt_wrong1 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart fmtsAt (fun l => fmtsAt l + l.len) := fun h => absurd (h.backs lA cA rfl rfl) (by decide +kernel)
theorem codesAt_wrong2 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart fmtsAt fmtsAt := fun h => absurd (h.backs lA cA rfl rfl) (by decide +kernel)
theorem codesAt_wrong3 : ¬Layouts sizeInfo fmtInfo codeInfo dataStart fmtsAt (fun l => fmtsAt l + (l.len + 1) * 8) := fun h => absurd (h.backs lA cA rfl rfl) (by decide +kernel)

/-! ### The constructor -/
/-- A SharedMemory() that gives the block of lA, or a new one of zeros -/
def mkA : Open := fun nm n => match n with | some n => .ok ⟨.str (cs "new"), some (List.replicate n 0)⟩ | none => if nm = .str (cs "n") then .ok ⟨nm, some (bytesOf cA [])⟩ else .error (builtinX "FileNotFoundError" ["OSError"] [])
theorem init_wrong1 : ¬Inits (fun mk q _ => slInit mk q) := fun h => absurd (h.attach mkA (.str (cs "n")) lA cA ⟨.str (cs "n"), some (bytesOf cA [])⟩ nofun hA (by decide +kernel) rfl) (by decide +kernel)
/-- An iterator is made a list first. -/
theorem init_wrong2 : ¬Inits (fun mk q nm => match q with | .many l true fin => slInit mk (.many l false fin) nm | q => slInit mk q nm) := fun h =>
  absurd (h.once mkA [⟨.int 5, none⟩] none ⟨.str (cs "new"), some (List.replicate 41 0)⟩ (List.replicate 41 0) nofun (fun y hy => by rw [List.mem_singleton.1 hy]; exact can_typed (.int (by decide))) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)) (by decide +kernel)
theorem bad_type : ¬Typed ⟨.int 1, some (cs "<enum 'Color'>")⟩ := fun h => h rfl
/-- An object of a subclass is stored as one of the class. -/
theorem init_wrong3 : ¬Inits (fun mk q nm => match q with | .many l o f => slInit mk (.many (l.map fun x => ⟨x.v, none⟩) o f) nm | q => slInit mk q nm) := fun h =>
  absurd (h.type mkA [] ⟨.int 1, some (cs "<enum 'Color'>")⟩ [] false none none nofun bad_type) (by decide +kernel)
/-- The exception of the iterator ends the sequence like StopIteration. -/
theorem init_wrong4 : ¬Inits (fun mk q nm => match q with | .many l o _ => slInit mk (.many l o none) nm | q => slInit mk q nm) := fun h => absurd (h.turn mkA [] false badShape none nofun) (by decide +kernel)
/-- A block of 8 bytes more is asked for. -/
theorem init_wrong5 : ¬Inits (fun mk q nm => match slInit mk q nm with | (r, some (n, some k)) => (r, some (n, some (k + 8))) | r => r) := fun h => by
  obtain ⟨s, c, e, _⟩ := h.made mkA [] none ⟨.str (cs "new"), some (List.replicate 16 0)⟩ (List.replicate 16 0) nofun (by decide) (by decide +kernel) rfl (by decide +kernel)
  exact absurd (show _ = some (V.none, some 16) from congrArg Prod.snd e) (by decide +kernel)
/-- A generator is refused, also an empty one. -/
theorem init_wrong8 : ¬Inits (fun mk q nm => match q with | .many _ true _ => (.error (typeX (cs "object of type 'generator' has no len()")), none) | q => slInit mk q nm) := fun h => absurd (h.drained mkA none) (by decide +kernel)
/-- The type of an object that is not iterable is called object. -/
theorem init_wrong9 : ¬Inits (fun mk q nm => match q with | .single t _ => slInit mk (.single t (cs "object")) nm | q => slInit mk q nm) := fun h => absurd (h.single mkA true (cs "type") none) (by decide +kernel)
/-- Without a sequence a name is needed. -/
theorem init_wrong6 : ¬Inits (fun mk q nm => if q = .none ∧ nm.getD .none = .none then (.error (Dt.valueX (cs "'name' can only be None if create=True")), none) else slInit mk q nm) := fun h => absurd (h.empty mkA).1 (by decide +kernel)
/-- An int that is too large is stored as 0. -/
theorem init_wrong7 : ¬Inits (fun mk q nm => match q with | .many l o f => slInit mk (.many (l.map fun x => match x with | ⟨.int j, none⟩ => ⟨.int (if fits j then j else 0), none⟩ | x => x) o f) nm | q => slInit mk q nm) := fun h => by
  have t : Typed ⟨.int (2 ^ 70), none⟩ := nofun
  have b : Brief ⟨.int (2 ^ 70), none⟩ := nofun
  exact absurd (h.wide mkA [] ⟨.int (2 ^ 70), none⟩ [] none ⟨.str (cs "new"), some (List.replicate 41 0)⟩ (List.replicate 41 0) (fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨t, b, _, rfl⟩) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) nofun ⟨2 ^ 70, rfl, by decide⟩) (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
