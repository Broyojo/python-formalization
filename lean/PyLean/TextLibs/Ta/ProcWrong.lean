import PyLean.TextLibs.Ta.BackWrong
import PyLean.TextLibs.Ta.ProcBack

/-! Wrong functions for reading the next member: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace PyLean.TextLibs.Ta.Pw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err)
local macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

/-- Digits only -/
def dig (s : T) : Py Int := if s ≠ [] ∧ s.all (fun c => decide (48 ≤ c ∧ c ≤ 57)) = true then .ok (decVal s : Int) else .error (.valueError "bad")
/-- One byte for each character; ASCII and UTF-8 refuse what is not below 128. `int` reads digits. -/
def W2 : Txt := { W0 with
  dec := fun e _ b => if (e = asciiT ∨ e = utf8T) ∧ b.any (· ≥ 128) = true then .error (.named "UnicodeDecodeError" "no") else .ok b
  int := dig }
abbrev Fl := B × Nat
/-- A file with the bytes and the position of the state -/
def fw : RW Fl where
  read n s := let r := (s.1.drop s.2).take n.toNat; (.ok r, (s.1, s.2 + r.length))
  tell s := (.ok (s.2 : Int), s)
  txt := W2
  intB := dig
def tar0 : Tar := ⟨7, [(cs "uname", cs "gu")], L1, strictT⟩
def st (b : B) (p : Nat := 0) : Tar × Fl := (tar0, (b, p))
/-- A next header that is always this member -/
def nx : TF := { t0 with name := cs "n//", type := [53], offset := 512 }
def nxt (t : TF := nx) : TM Fl TF := pure t
def ty (c : Nat) (size : Int := 5) (name : String := "f") : TF := { t0 with type := [c], size := size, name := cs name, offset := 3 }
def after (f : TF → TF) (m : TM Fl TF) : TM Fl TF := do let t ← m; pure (f t)
def offs (g : TF → Tar → Int) (m : TM Fl TF) : TM Fl TF := do let t ← m; set_ fun s => { s with offset := g t s }; pure t
/-- `_proc_builtin`: the data left out; data for each type; the slashes kept; the pax_headers of the archive left out; offset_data left out -/
theorem builtin_wrong : (¬BuiltinSpec (F := Nat) fw fun t => offs (fun t _ => t.offsetData) (procBuiltin fw t)) ∧ (¬BuiltinSpec (F := Nat) fw fun t => offs (fun n _ => n.offsetData + 512) (procBuiltin fw t)) ∧ (¬BuiltinSpec (F := Nat) fw fun t => after (fun n => { n with name := t.name }) (procBuiltin fw t)) ∧
    (¬BuiltinSpec (F := Nat) fw fun t => after (fun n => { n with uname := t.uname }) (procBuiltin fw t)) ∧ ¬BuiltinSpec (F := Nat) fw fun t => after (fun n => { n with offsetData := 0 }) (procBuiltin fw t) :=
  ⟨ko builtin_spec fw, ty 48, st [1, 2] 1, ko builtin_spec fw, ty 53, st [1, 2] 1, ko builtin_spec fw, ty 53 0 "d//", st [1, 2] 1, ko builtin_spec fw, ty 48, st [1, 2] 1, ko builtin_spec fw, ty 48, st [1, 2] 1⟩
/-- `_proc_gnulong`: the name put in for a link too; all slashes taken away; the offset of the next header kept; every exception as a SubsequentHeaderError; a HeaderError as it is; the bytes behind the byte 0 kept -/
theorem longName_wrong : (¬LongNameSpec (F := Nat) fw fun a => procLong fw a.1 { a.2 with type := [76] }) ∧ (¬LongNameSpec (F := Nat) fw fun a => after (fun n => { n with name := bare n.name }) (procLong fw a.1 a.2)) ∧ (¬LongNameSpec (F := Nat) fw fun a => after (fun n => { n with offset := 512 }) (procLong fw a.1 a.2)) ∧
    (¬LongNameSpec (F := Nat) fw fun a => procLong fw (tryX a.1 fun _ => some (raise (hdrErr "x"))) a.2) ∧ (¬LongNameSpec (F := Nat) fw fun a => do let _ ← low (safeRead fw.read 512); a.1) ∧ ¬LongNameSpec (F := Nat) fw fun a => after (fun n => { n with name := n.name ++ [0] }) (procLong fw a.1 a.2) :=
  ⟨ko longName_spec fw, (nxt, ty 75), st (cs "ab"), ko longName_spec fw, (nxt, ty 76), st (cs "ab//"), ko longName_spec fw, (nxt, ty 76), st (cs "ab"), ko longName_spec fw, (raise (.named "OSError" "x"), ty 76), st (cs "ab"), ko longName_spec fw, (raise (hdrErr "x"), ty 76), st (cs "ab"), ko longName_spec fw, (nxt { nx with type := [48] }, ty 76), st (cs "ab" ++ [0, 7])⟩
/-- A block with the pairs (1, 2) and (3, 0), and no other behind it -/
def extB : B := cs "00000000001\x00" ++ cs "00000000002\x00" ++ cs "00000000003\x00" ++ List.replicate 476 0
def sp : TF := { ty 83 with structs := some ([(8, 9)], true, 99) }
/-- `_proc_sparse`: the blocks not read; the pairs with a 0 kept; the size kept; _sparse_structs kept; the original size for the next header; a member without _sparse_structs let through -/
theorem sparse_wrong : (¬SparseSpec (F := Nat) fw fun a => procSparse fw a.1 { a.2 with structs := a.2.structs.map fun x => (x.1, false, x.2.2) }) ∧ (¬SparseSpec (F := Nat) fw fun a => after (fun n => { n with sparse := n.sparse.map (· ++ [(3, 0)]) }) (procSparse fw a.1 a.2)) ∧ (¬SparseSpec (F := Nat) fw fun a => after (fun n => { n with size := a.2.size }) (procSparse fw a.1 a.2)) ∧
    (¬SparseSpec (F := Nat) fw fun a => after (fun n => { n with structs := a.2.structs }) (procSparse fw a.1 a.2)) ∧ (¬SparseSpec (F := Nat) fw fun a => offs (fun n _ => n.offsetData + n.size) (procSparse fw a.1 a.2)) ∧ ¬SparseSpec (F := Nat) fw fun a => if a.2.structs = none then pure a.2 else procSparse fw a.1 a.2 :=
  ⟨ko sparse_spec fw, (3, sp), st extB, ko sparse_spec fw, (3, sp), st extB, ko sparse_spec fw, (3, sp), st extB, ko sparse_spec fw, (3, sp), st extB, ko sparse_spec fw, (3, sp), st extB, ko sparse_spec fw, (3, ty 83), st extB⟩
def recs : B := cs "11 size=77\n" ++ cs "15 path=long/p\n"
def pt (c : Nat) (n : Nat := 26) : TF := ty c n
def fileN : TF := { nx with type := [48], name := cs "n" }
/-- `_proc_pax`: a global header as one for the member; one for the member as global; the type X as g; the offset of the next header kept; the offset of the archive not made anew for a size; the dictionary of the archive before the next header; every exception as a SubsequentHeaderError; no map -/
theorem procPax_wrong : (¬ProcPaxSpec (F := Nat) fw fun a => procPax fw a.1 { a.2 with type := if a.2.type = [103] then [120] else a.2.type }) ∧ (¬ProcPaxSpec (F := Nat) fw fun a => procPax fw a.1 { a.2 with type := [103] }) ∧ (¬ProcPaxSpec (F := Nat) fw fun a => procPax fw a.1 { a.2 with type := if a.2.type = [88] then [103] else a.2.type }) ∧
    (¬ProcPaxSpec (F := Nat) fw fun a => after (fun n => { n with offset := 512 }) (procPax fw a.1 a.2)) ∧ (¬ProcPaxSpec (F := Nat) fw fun a => offs (fun _ _ => 7) (procPax fw a.1 a.2)) ∧ (¬ProcPaxSpec (F := Nat) fw fun a => procPax fw (tryX a.1 fun _ => some (raise (hdrErr "x"))) a.2) ∧ ¬ProcPaxSpec (F := Nat) fw fun a => after (fun n => { n with sparse := none }) (procPax fw a.1 a.2) :=
  ⟨ko procPax_spec fw, (nxt fileN, pt 103), st recs, ko procPax_spec fw, (nxt fileN, pt 120), st recs, ko procPax_spec fw, (nxt fileN, pt 88), st recs, ko procPax_spec fw, (nxt fileN, pt 120), st recs, ko procPax_spec fw, (nxt fileN, pt 120), st recs, ko procPax_spec fw, (raise (.named "OSError" "x"), pt 120), st recs,
    ko procPax_spec fw, (nxt fileN, pt 120 22), st (cs "22 GNU.sparse.map=1,2\n")⟩
def recF (b : B) : Py (List Raw × Option Bool) := recordsOf (b.length + 1) b [] none
theorem one_rec : Many (cs "11 size=77\n") [(11, cs "size", cs "77")] := by
  have := Many.cons (r := cs "11 size=77\n") (rest := []) (len := 11) (key := cs "size") (val := cs "77") ⟨cs "11", by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide⟩ .nil
  exact this
/-- The records: a byte 0 as an error; the end of the buffer as an error; anything else as the end; hdrcharset not seen -/
theorem records_wrong : (¬RecordsSpec fun b => if 0 ∈ b then .error (hdrErr "invalid header") else recF b) ∧ (¬RecordsSpec fun b => if b.getLast? = some 10 then .error (hdrErr "invalid header") else recF b) ∧ (¬RecordsSpec fun b => match recF b with | .error _ => .ok ([], none) | x => x) ∧ ¬RecordsSpec fun b => (recF b).map fun x => (x.1, some true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => (H _ [0] _ one_rec).1 rfl
  · no fun H => (H _ [] _ one_rec).1 rfl
  · intro H
    have := (H [] [9] [] .nil).2 (by decide) (by
      rintro r rest len key val h ⟨d, e, d0, _, dd, _⟩
      cases d with
      | nil => exact d0 rfl
      | cons c d => rw [e] at h; have : 9 = c := by injection h
                    have := (dd c List.mem_cons_self).1; omega)
    revert this; decide +kernel
  · no fun H => (H _ [] _ one_rec).1 rfl
/-- The law of the records: the last one lost; the length without itself -/
theorem recordsLaw_wrong : (¬RecordsLaw fun b => (recF b).map fun x => (x.1.dropLast, x.2)) ∧ ¬RecordsLaw fun b => (recF b).map fun x => (x.1.map fun r => (r.1 - 2, r.2), x.2) := by
  have r1 : IsRecord (cs "size") (cs "77") (cs "11 size=77\n") ∧ cs "size" ≠ [] ∧ 61 ∉ cs "size" ∧ digs (cs "11 size=77\n").length ≤ 20 := by
    refine ⟨⟨11, by decide +kernel, by decide +kernel, ?_⟩, by decide, by decide, by decide +kernel⟩
    intro m h
    have t : ∀ m < 11, m ≠ (cs "size").length + (cs "77").length + 3 + digs m := by decide +kernel
    exact Nat.le_of_not_lt fun c => t m c h
  have go : ∀ {f : B → Py (List Raw × Option Bool)}, RecordsLaw f → (f (cs "11 size=77\n")).map (·.1) = .ok [(11, cs "size", cs "77")] := by
    intro f H
    have := H [(cs "size", cs "77")] [cs "11 size=77\n"] 0 rfl (by intro p hp; cases List.mem_singleton.1 hp; exact r1)
    obtain ⟨ch, h⟩ := this; replace h : f (cs "11 size=77\n") = .ok ([(11, cs "size", cs "77")], ch) := h
    rw [h]; rfl
  exact ⟨by no fun H => go H, by no fun H => go H⟩
/-- What goes into the dictionary: nothing after an exception; the values of the names in UTF-8 only; the first of two equal keys -/
theorem fill_wrong : (¬FillSpec fw fun e t r l d => match fillGo fw e t r l d with | (.error x, _) => (.error x, d) | x => x) ∧ (¬FillSpec fw fun e t r l d => fillGo fw utf8T utf8T r l d) ∧ ¬FillSpec fw fun e t r l d => fillGo fw e t r l.reverse d := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => ((H.2.2 L1 L1 strictT [(9, cs "k", cs "v")] [(cs "k", cs "v")] [] (by decide +kernel)).2 (9, cs "k", [200]) [] (.named "UnicodeDecodeError" "no") (by decide +kernel))
  · no fun H => (H.2.2 L1 L1 strictT [(9, cs "path", [200])] [(cs "path", [200])] [] (by decide +kernel)).1
  · no fun H => (H.2.2 L1 L1 strictT [(9, cs "k", cs "v"), (9, cs "k", cs "w")] [(cs "k", cs "v"), (cs "k", cs "w")] [] (by decide +kernel)).1
def r00 : List Raw := [(9, cs "GNU.sparse.offset", cs "1"), (9, cs "GNU.sparse.numbytes", cs "2")]
/-- 0.0: offset and length exchanged; a value that is no number left out; the ValueError as it is -/
theorem s00_wrong : (¬S00Spec (F := Nat) fw fun l n => (sparse00 fw l n).map fun n => { n with sparse := n.sparse.map (·.map Prod.swap) }) ∧ (¬S00Spec (F := Nat) fw fun l n => sparse00 fw (l.filter fun r => (dig r.2.2).toOption.isSome) n) ∧ ¬S00Spec (F := Nat) fw fun l n => match sparse00 fw l n with | .error _ => .error (.valueError "bad") | x => x := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => (H r00 t0).1 [1] [2] (by decide +kernel) (by decide +kernel)
  · no fun H => (H [(9, cs "GNU.sparse.offset", cs "x")] t0).2 [] (9, cs "GNU.sparse.offset", cs "x") [] (hdrErr "invalid header") rfl (.inl rfl) (by decide +kernel) (by simp)
  · no fun H => (H [(9, cs "GNU.sparse.offset", cs "x")] t0).2 [] (9, cs "GNU.sparse.offset", cs "x") [] (hdrErr "invalid header") rfl (.inl rfl) (by decide +kernel) (by simp)
/-- 0.1: offset and length exchanged; no KeyError; the ValueError as an InvalidHeaderError -/
theorem s01_wrong : (¬S01Spec (F := Nat) fw fun d n => (sparse01 fw d n).map fun n => { n with sparse := n.sparse.map (·.map Prod.swap) }) ∧ (¬S01Spec (F := Nat) fw fun d n => if d = [] then .ok n else sparse01 fw d n) ∧ ¬S01Spec (F := Nat) fw fun d n => match sparse01 fw d n with | .error (.valueError _) => .error (hdrErr "invalid header") | x => x := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => ((H [(cs "GNU.sparse.map", cs "1,2")] t0).2 [cs "1", cs "2"] (by decide) (by decide) (by decide +kernel)).1 [1, 2] (by decide +kernel)
  · no fun H => (H [] t0).1 rfl
  · no fun H => ((H [(cs "GNU.sparse.map", cs "x")] t0).2 [cs "x"] (by decide) (by decide) (by decide +kernel)).2 [] (cs "x") [] (.valueError "bad") rfl (by simp) (by decide +kernel)
/-- 1.0: offset and length exchanged; offset_data left out; as many numbers as pairs; a missing newline let through -/
theorem s10_wrong : (¬S10Spec (F := Nat) fw fun n => after (fun n => { n with sparse := n.sparse.map (·.map Prod.swap) }) (sparse10 fw n)) ∧ (¬S10Spec (F := Nat) fw fun n => after (fun m => { m with offsetData := n.offsetData }) (sparse10 fw n)) ∧ (¬S10Spec (F := Nat) fw fun n => after (fun m => { m with sparse := some [] }) (sparse10 fw n)) ∧ ¬S10Spec (F := Nat) fw fun n => tryX (sparse10 fw n) fun _ => some (pure n) :=
  ⟨ko s10_spec fw, t0, st (cs "1\n3\n4\n"), ko s10_spec fw, t0, st (cs "1\n3\n4\n"), ko s10_spec fw, t0, st (cs "1\n3\n4\n"), ko s10_spec fw, t0, st (cs "1\n3\n4")⟩
/-- `_proc_member`: K, X or S as a member of its own; an unknown type refused -/
theorem member_wrong : (¬MemberSpec (F := Nat) fw fun a => if a.2.2.type = [75] then procBuiltin fw a.2.2 else procMember fw a.1 a.2.1 a.2.2) ∧ (¬MemberSpec (F := Nat) fw fun a => if a.2.2.type = [88] then procBuiltin fw a.2.2 else procMember fw a.1 a.2.1 a.2.2) ∧ (¬MemberSpec (F := Nat) fw fun a => if a.2.2.type = [83] then procBuiltin fw a.2.2 else procMember fw a.1 a.2.1 a.2.2) ∧
    ¬MemberSpec (F := Nat) fw fun a => if a.2.2.type ∈ supported ∨ a.2.2.type = [120] ∨ a.2.2.type = [103] ∨ a.2.2.type = [88] then procMember fw a.1 a.2.1 a.2.2 else raise (hdrErr "x") :=
  ⟨ko member_spec fw, (3, nxt, ty 75), st (cs "ab"), ko member_spec fw, (3, nxt fileN, pt 88), st recs, ko member_spec fw, (3, nxt, sp), st extB, ko member_spec fw, (3, nxt, ty 90), st []⟩
/-- `_fromtarfile`: always with dircheck; the offset behind the header; the member without `_proc_member`; and `fromtarfile`: without dircheck; the offset behind the header; the number of the archive kept -/
theorem from_wrong : (¬FromSpec (F := Nat) fw fun a => fromTar fw a.1 (a.2.1 + 1) true) ∧ (¬FromSpec (F := Nat) fw fun a => after (fun n => { n with offset := n.offset + 512 }) (fromTar fw a.1 (a.2.1 + 1) a.2.2)) ∧ (¬FromSpec (F := Nat) fw fun a => do let b ← low (fw.read 512); lift (frombuf' W2 b L1 strictT a.2.2)) :=
  ⟨ko from_spec fw, (3, 0, false), st kOld.bytes, ko from_spec fw, (3, 0, true), st kOld.bytes, ko from_spec fw, (3, 0, true), st kOld.bytes⟩
theorem fromTop_wrong : (¬FromTopSpec (F := Nat) fw fun a => fromTar fw a.1 (a.2 + 1) false) ∧ (¬FromTopSpec (F := Nat) fw fun a => after (fun n => { n with offset := n.offset + 512 }) (fromtarfile fw a.1 (a.2 + 1))) ∧ ¬FromTopSpec (F := Nat) fw fun a => offs (fun _ _ => 7) (fromtarfile fw a.1 (a.2 + 1)) :=
  ⟨ko fromTop_spec fw, (3, 0), st kOld.bytes, ko fromTop_spec fw, (3, 0), st kOld.bytes, ko fromTop_spec fw, (3, 0), st kOld.bytes⟩
end PyLean.TextLibs.Ta.Pw
