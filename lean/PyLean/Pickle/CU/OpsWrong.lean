import PyLean.Pickle.CU.Ops
import PyLean.Pickle.CU.ReadWrong

/-! Wrong functions that do not have the laws of `Ops.lean`. -/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω : Type}

/-- New objects have numbers that show what they were made of. -/
def EO : Out Nat := {
  strtod := fun l => if l.headD 0 = 101 then .error (.user 1) else .ok (l.length, 1), newFloat := fun d s => (1000 + d, s + 1), newBytes := fun b s => (2000 + b.length, s + 1)
  escape := fun b p s => (if b = [9] then .error (.user 9) else .ok (b ++ [1]), p, s + 10), fromEncoded := fun b e r p s => (if b = [8, 1] then .error (.user 8) else .ok (3000 + 100 * b.length + 10 * e.length + r.length), p, s + 100)
  decode := fun b e r p s => (.ok (4000 + 100 * b.length + 10 * e.length + r.length), p, s + 100), ascii := fun b p s => (if b = [200] then .error (.user 200) else if b = [201] then .error (.user 201) else .ok (5000 + b.length), p, s + 1)
  isDecodeError := fun e => e = .user 200, call1 := fun f a p s => (if a = 6 then .error (.user 6) else .ok (6000 + 10 * f + a), p, s + 1)
  iterNext := fun i p s => (if i = 5 then .error (.user 5) else if i = 4 then .ok none else .ok (some (7000 + i)), p, s + 1), view := fun o p s => (if o = 5 then .error (.user 5) else .ok (8000 + o, o = 4), p, s + 1), setReadonly := fun v s => s + v
  parseInt := fun l => if l.headD 0 = 101 then .error (.user 1) else .ok ((l.headD 0).toNat - 50) }
/-- A line of `n` bytes is read. -/
def ln (l : Bytes) : M Nat Nat := fun u s => (.ok l.length, { u with line := l ++ [0] }, s)
/-- An unpickler with the objects 3 and 4, the encoding ASCII and `persistent_load` 7 -/
def o1 : U := { newU with stack := [3, 4], encoding := some "ASCII", errors := some "strict", persLoad := some 7, buffers := some 1 }
/-- The mark is above both objects. -/
def oM : U := { o1 with markSet := true, fence := 2, marks := [2] }
def show2 : Nat → Nat → M Nat Unit := fun i o => failU (.user (1000 * i + o))

abbrev LF := Out Nat → M Nat Nat → M Nat Unit
/-- What follows the number is not looked at. -/
def wLd1 : LF := fun E rl => loadFloat { E with strtod := fun l => (E.strtod l).map fun x => (x.1, l.length) } rl
/-- An empty line is no truncated data. -/
def wLd2 : LF := fun E rl => loadFloat E fun u s => match rl u s with | (.ok n, z) => (.ok (max n 2), z) | z => z
/-- An exception of the conversion becomes the ValueError of the opcode. -/
def wLd3 : LF := fun E rl => loadFloat { E with strtod := fun l => match E.strtod l with | .error _ => .error (.py (.valueError "could not convert string to float")) | z => z } rl
/-- A NUL behind the number is an error. -/
def wLd4 : LF := fun E rl => loadFloat { E with strtod := fun l => (E.strtod l).map fun x => (x.1, if l.getD x.2 0 = 0 then 0 else x.2) } rl
theorem wLd1_no : ¬FloatLaw wLd1 := fun h => absurd (congrArg ob (((h EO (ln [1, 2, 10]) o1 0).2 _ _ _ rfl).2 (by decide) |>.2 _ _ rfl _ rfl |>.1 (by decide) (by decide))) (by decide +kernel)
theorem wLd2_no : ¬FloatLaw wLd2 := fun h => absurd (congrArg ob (((h EO (ln [10]) o1 0).2 _ _ _ rfl).1 (by decide))) (by decide +kernel)
theorem wLd3_no : ¬FloatLaw wLd3 := fun h => absurd (congrArg ob (((h EO (ln [101, 10]) o1 0).2 _ _ _ rfl).2 (by decide) |>.1 _ rfl)) (by decide +kernel)
theorem wLd4_no : ¬FloatLaw wLd4 := fun h => absurd (congrArg ob (((h EO (ln [1, 0, 2, 10]) o1 0).2 _ _ _ rfl).2 (by decide) |>.2 _ _ rfl _ rfl |>.2 (.inr rfl) _ _ rfl)) (by decide +kernel)

abbrev RO1 := Out Nat → (Nat → M Nat Bytes) → M Nat Unit
/-- Little endian -/
def wBf4 : RO1 := fun E read => bindU (read 8) fun b => pushNew (E.newFloat (le b))
/-- Four bytes -/
def wBf5 : RO1 := fun E read => bindU (read 4) fun b => pushNew (E.newFloat (be b))
/-- -1.0 is taken for an error. -/
def wBf6 : RO1 := fun E read => bindU (read 8) fun b => if be b = 0xbff0000000000000 then failU stuck else pushNew (E.newFloat (be b))
theorem wBf4_no : ¬BinfloatLaw wBf4 := fun h => absurd (congrArg ob ((h EO (ans [1, 0, 0, 0, 0, 0, 0, 0]) o1 0).2 _ _ _ rfl _ (num_le _) _ _ rfl)) (by decide +kernel)
theorem wBf5_no : ¬BinfloatLaw wBf5 := fun h => absurd (congrArg ob ((h EO no o1 0).1 _ _ _ rfl)) (by decide +kernel)
theorem wBf6_no : ¬BinfloatLaw wBf6 := fun h => absurd (congrArg ob ((h EO (ans [0xbf, 0xf0, 0, 0, 0, 0, 0, 0]) o1 0).2 _ _ _ rfl _ (num_le _) _ _ rfl)) (by decide +kernel)

/-- Text also for the encoding "bytes" -/
def wSg1 : LF := fun E rl => loadString { E with newBytes := fun b s => match E.fromEncoded b "bytes" "strict" newU.pub s with | (.ok o, _, s) => (o, s) | z => (0, z.2.2) } rl
/-- Different quotes are accepted. -/
def wSg2 : LF := fun E rl => bindU rl fun n u s => loadString E (fun u s => (.ok n, u, s)) { u with line := u.line.map fun c => if c = 0x22 then 0x27 else c } s
/-- The escapes stay. -/
def wSg3 : LF := fun E => loadString { E with escape := fun b p s => (.ok b, p, s) }
/-- `errors` is always "strict". -/
def wSg4 : LF := fun E => loadString { E with fromEncoded := fun b e _ => E.fromEncoded b e "strict" }
/-- A string without quotes is taken as it is. -/
def wSg5 : LF := fun E rl => bindU rl fun n u s => if (u.line.headD 0) ≠ 0x27 ∧ (u.line.headD 0) ≠ 0x22 then bindU (ask (E.fromEncoded (u.line.take (n - 1)) "ASCII" "strict")) push u s else loadString E (fun u s => (.ok n, u, s)) u s
def sgUse {f : LF} (h : StringLaw f) (l : Bytes) (u : U) := (h EO (ln l) u 0).2 _ _ _ rfl
theorem noQ {l : Bytes} (a b : UInt8) (h1 : a = 39 → b ≠ 39) (h2 : a = 34 → b ≠ 34) (ha : l.head? = some a) (hb : l.getLast? = some b) : ¬∃ t, Quoted l t := by
  rintro ⟨t, x | x⟩ <;> subst x <;> rw [List.getLast?_concat] at hb <;> cases ha <;> cases hb
  · exact h1 rfl rfl
  · exact h2 rfl rfl
theorem wSg1_no : ¬StringLaw wSg1 := fun h => absurd (congrArg ob (((sgUse h [0x27, 5, 0x27, 10] { o1 with encoding := some "bytes" }).1 [5] (.inl rfl)).2 _ _ _ rfl |>.1 rfl _ _ rfl)) (by decide +kernel)
theorem wSg2_no : ¬StringLaw wSg2 := fun h => absurd (congrArg ob ((sgUse h [0x27, 5, 0x22, 10] o1).2 (noQ 39 34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)
theorem wSg3_no : ¬StringLaw wSg3 := fun h => absurd (congrArg ob (((sgUse h [0x27, 9, 0x27, 10] o1).1 [9] (.inl rfl)).1 _ _ _ rfl)) (by decide +kernel)
theorem wSg4_no : ¬StringLaw wSg4 := fun h => absurd (congrArg ob (((sgUse h [0x27, 5, 0x27, 10] { o1 with errors := some "ignore2" }).1 [5] (.inl rfl)).2 _ _ _ rfl |>.2 _ _ rfl (by decide) rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wSg5_no : ¬StringLaw wSg5 := fun h => absurd (congrArg ob ((sgUse h [5, 10] o1).2 (noQ 5 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)

abbrev BS := Out Nat → (Nat → M Nat Bytes) → Nat → M Nat Unit
/-- Four bytes without a sign -/
def wBs1 : BS := fun E read k => bindU (read k) fun b u s => bindU (read (le b)) (fun d u s => if u.encoding.getD "" = "bytes" then pushNew (E.newBytes d) u s else bindU (ask (E.decode d (u.encoding.getD "") (u.errors.getD ""))) push u s) u s
/-- One byte with a sign -/
def wBs2 : BS := fun E read k => bindU (read k) fun b u s => if k = 1 ∧ 128 ≤ le b then (.error (unp "BINSTRING pickle has negative byte count"), u, s) else loadBinstring E (fun n => if n = k then (fun u s => (.ok b, u, s)) else read n) k u s
/-- Always text -/
def wBs3 : BS := fun E read k => bindU (read k) fun b => bindU (read (le b)) fun d u => bindU (ask (E.decode d (u.encoding.getD "") (u.errors.getD ""))) push u
/-- Always ASCII -/
def wBs4 : BS := fun E => loadBinstring { E with decode := fun d _ r => E.decode d "ASCII" r }
/-- `k` bytes say `n`; any other size is raised. -/
def sz (b : Bytes) : Nat → M Nat Bytes := fun n => if n = b.length then fun u s => (.ok b, u, s) else if n ≤ 3 then (fun u s => (.ok (List.replicate n 7), u, s)) else failU (.user n)
def bsUse {f : BS} (h : BinstringLaw f) (b : Bytes) (u : U) := (h EO (sz b) b.length u 0).2 b u 0 (by simp [sz]) _ rfl (num_le _)
theorem wBs1_no : ¬BinstringLaw wBs1 := fun h => absurd (congrArg ob ((bsUse h [0, 0, 0, 128] o1).1 rfl (by decide +kernel))) (by decide +kernel)
theorem wBs2_no : ¬BinstringLaw wBs2 := fun h => absurd (congrArg ob (((bsUse h [200] o1).2 (.inl (by decide))).1 (.user 200) _ _ rfl)) (by decide +kernel)
theorem wBs3_no : ¬BinstringLaw wBs3 := fun h => absurd (congrArg ob (((bsUse h [2] { o1 with encoding := some "bytes" }).2 (.inl (by decide))).2 _ _ _ rfl |>.1 rfl _ _ rfl)) (by decide +kernel)
theorem wBs4_no : ¬BinstringLaw wBs4 := fun h => absurd (congrArg ob (((bsUse h [2] { o1 with encoding := some "latin-1" }).2 (.inl (by decide))).2 _ _ _ rfl |>.2 _ _ rfl (by decide) rfl |>.2 _ _ _ rfl)) (by decide +kernel)

abbrev O0 := Out Nat → M Nat Unit
/-- The iterable itself is pushed. -/
def wNb1 : O0 := fun _ u s => match u.buffers with | none => loadNextBuffer EO u s | some i => push i u s
/-- StopIteration for an end -/
def wNb2 : O0 := fun E u s => match loadNextBuffer E u s with | (.error (.py (.named _ "not enough out-of-band buffers")), z) => (.error (.py (.named "StopIteration" "")), z) | z => z
/-- An exception of the iterator is an end. -/
def wNb3 : O0 := fun E => loadNextBuffer { E with iterNext := fun i p s => match E.iterNext i p s with | (.error _, z) => (.ok none, z) | z => z }
/-- None is pushed if there are no buffers. -/
def wNb4 : O0 := fun E u s => match u.buffers with | none => push 0 u s | some _ => loadNextBuffer E u s
theorem wNb1_no : ¬NextBufferLaw wNb1 := fun h => absurd (congrArg ob (((h EO o1 0).2 1 rfl).2 _ _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem wNb2_no : ¬NextBufferLaw wNb2 := fun h => absurd (congrArg ob (((h EO { o1 with buffers := some 4 } 0).2 4 rfl).2 _ _ _ rfl |>.1 rfl)) (by decide +kernel)
theorem wNb3_no : ¬NextBufferLaw wNb3 := fun h => absurd (congrArg ob (((h EO { o1 with buffers := some 5 } 0).2 5 rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wNb4_no : ¬NextBufferLaw wNb4 := fun h => absurd (congrArg ob ((h EO { o1 with buffers := none } 0).1 rfl)) (by decide +kernel)

/-- The view always takes the place of the object. -/
def wRb1 : O0 := fun E => loadReadonlyBuffer { E with view := fun o p s => match E.view o p s with | (.ok v, z) => (.ok (v.1, false), z) | (.error e, z) => (.error e, z) }
/-- The view stays writable. -/
def wRb2 : O0 := fun E => loadReadonlyBuffer { E with setReadonly := fun _ s => s }
/-- The view is pushed above the object. -/
def wRb3 : O0 := fun E => bindU top fun o => bindU (ask (E.view o)) fun v u s => if v.2 = false then (.ok (), { u with stack := v.1 :: u.stack }, E.setReadonly v.1 s) else (.ok (), u, s)
/-- An object below a mark is taken. -/
def wRb4 : O0 := fun E u s => match loadReadonlyBuffer E { u with fence := 0 } s with | (r, v, s) => (r, { v with fence := u.fence }, s)
theorem t1 : Top o1 3 [4] := ⟨rfl, by decide⟩
theorem wRb1_no : ¬ReadonlyLaw wRb1 := fun h => absurd (congrArg ob (((h EO { o1 with stack := [4] } 0).2 4 [] ⟨rfl, by decide⟩).2 _ _ _ rfl |>.1 rfl)) (by decide +kernel)
theorem wRb2_no : ¬ReadonlyLaw wRb2 := fun h => absurd (congrArg ob (((h EO o1 0).2 3 [4] t1).2 _ _ _ rfl |>.2 rfl)) (by decide +kernel)
theorem wRb3_no : ¬ReadonlyLaw wRb3 := fun h => absurd (congrArg ob (((h EO o1 0).2 3 [4] t1).2 _ _ _ rfl |>.2 rfl)) (by decide +kernel)
theorem wRb4_no : ¬ReadonlyLaw wRb4 := fun h => absurd (congrArg ob ((h EO oM 0).1 (by decide))) (by decide +kernel)

/-- An empty id is truncated data. -/
def wPd1 : LF := fun E rl => bindU rl fun n u s => if n < 2 then badReadline u s else loadPersid E (fun u s => (.ok n, u, s)) u s
/-- UnicodeDecodeError goes on. -/
def wPd2 : LF := fun E => loadPersid { E with isDecodeError := fun _ => false }
/-- Every exception of the conversion gets the text. -/
def wPd3 : LF := fun E => loadPersid { E with isDecodeError := fun _ => true }
/-- The newline is a part of the id. -/
def wPd4 : LF := fun E rl => loadPersid E (bindU rl fun n u s => (.ok (n + 1), u, s))
/-- The id is the answer; `persistent_load` is not called. -/
def wPd5 : LF := fun E => loadPersid { E with call1 := fun _ a p s => (.ok a, p, s) }
def pdUse {f : LF} (h : PersidLaw f) (l : Bytes) := (h EO (ln l) o1 0).2 _ _ _ rfl
theorem wPd1_no : ¬PersidLaw wPd1 := fun h => absurd (congrArg ob (((pdUse h [10]).2 (by decide)).2 _ _ _ 7 rfl rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wPd2_no : ¬PersidLaw wPd2 := fun h => absurd (congrArg ob (((pdUse h [200, 10]).2 (by decide)).1 _ _ _ rfl |>.1 rfl)) (by decide +kernel)
theorem wPd3_no : ¬PersidLaw wPd3 := fun h => absurd (congrArg ob (((pdUse h [201, 10]).2 (by decide)).1 _ _ _ rfl |>.2 (by decide +kernel))) (by decide +kernel)
theorem wPd4_no : ¬PersidLaw wPd4 := fun h => absurd (congrArg ob (((pdUse h [1, 10]).2 (by decide)).2 _ _ _ 7 rfl rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wPd5_no : ¬PersidLaw wPd5 := fun h => absurd (congrArg ob (((pdUse h [1, 10]).2 (by decide)).2 _ _ _ 7 rfl rfl |>.2 _ _ _ rfl)) (by decide +kernel)

/-- The id stays on the stack. -/
def wBp1 : O0 := fun E => bindU top fun o => bindU (ask (E.call1 7 o)) push
/-- After an exception the id is there again. -/
def wBp2 : O0 := fun E u s => match loadBinpersid E u s with | (.error e, v, s) => (.error e, { v with stack := u.stack }, s) | z => z
/-- An id below a mark is taken. -/
def wBp3 : O0 := fun E u s => match loadBinpersid E { u with fence := 0 } s with | (r, v, s) => (r, { v with fence := u.fence }, s)
theorem wBp1_no : ¬BinpersidLaw wBp1 := fun h => absurd (congrArg ob (((h EO o1 0).2 3 [4] 7 t1 rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wBp2_no : ¬BinpersidLaw wBp2 := fun h => absurd (congrArg ob (((h EO { o1 with stack := [6] } 0).2 6 [] 7 ⟨rfl, by decide⟩ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wBp3_no : ¬BinpersidLaw wBp3 := fun h => absurd (congrArg ob ((h EO oM 0).1 (by decide))) (by decide +kernel)

abbrev GO := Out Nat → M Nat Nat → (Nat → M Nat Nat) → M Nat Unit
/-- A negative index is a ValueError. -/
def wGo1 : GO := fun E => loadGet { E with parseInt := fun l => match E.parseInt l with | .ok i => if i < 0 then .error (.py (.valueError "negative GET argument")) else .ok i | z => z }
/-- The exception of `int` is another one. -/
def wGo2 : GO := fun E => loadGet { E with parseInt := fun l => match E.parseInt l with | .error _ => .error (.py (.valueError "could not convert string to int")) | z => z }
/-- Too large a number is missing in the memo. -/
def wGo3 : GO := fun E rl get u s => match loadGet E rl get u s with | (.error (.py (.overflowError _)), z) => (.error (unp "Memo value not found at index -1"), z) | z => z
/-- An empty line is no truncated data. -/
def wGo4 : GO := fun E rl => loadGet E fun u s => match rl u s with | (.ok n, z) => (.ok (max n 2), z) | z => z
def gt (i : Nat) : M Nat Nat := if i < 100 then fun u s => (.ok i, u, s) else failU (.user i)
theorem wGo1_no : ¬GetOpLaw wGo1 := fun h => absurd (congrArg ob ((((h EO (ln [49, 10]) gt o1 0).2 _ _ _ rfl).2 (by decide) |>.2 (-1) (by decide +kernel) |>.2 18446744073709551615 (by decide) (.inr ⟨by decide, by decide⟩)).1 (.user 18446744073709551615) _ _ rfl)) (by decide +kernel)
theorem wGo2_no : ¬GetOpLaw wGo2 := fun h => absurd (congrArg ob (((h EO (ln [101, 10]) gt o1 0).2 _ _ _ rfl).2 (by decide) |>.1 _ rfl)) (by decide +kernel)
theorem wGo3_no : ¬GetOpLaw wGo3 := fun h => absurd (congrArg ob (((h { EO with parseInt := fun _ => .ok 9223372036854775808 } (ln [51, 10]) gt o1 0).2 _ _ _ rfl).2 (by decide) |>.2 _ rfl |>.1 (.inr (by decide)))) (by decide +kernel)
theorem wGo4_no : ¬GetOpLaw wGo4 := fun h => absurd (congrArg ob (((h EO (ln [10]) gt o1 0).2 _ _ _ rfl).1 (by decide))) (by decide +kernel)

abbrev PO := (Nat → M Nat Bytes) → (Nat → Nat → M Nat Unit) → M Nat Unit
/-- The object is popped. -/
def wPo1 : PO := fun read put => bindU (read 1) fun b => bindU pop fun o => put (b.headD 0).toNat o
/-- The stack is looked at first. -/
def wPo2 : PO := fun read put => bindU top fun o => bindU (read 1) fun b => put (b.headD 0).toNat o
/-- The byte has a sign. -/
def wPo3 : PO := fun read put => bindU (read 1) fun b => bindU top fun o => put (if 128 ≤ (b.headD 0).toNat then 256 - (b.headD 0).toNat else (b.headD 0).toNat) o
/-- An object below a mark is taken. -/
def wPo4 : PO := fun read put u s => match loadBinput read put { u with fence := 0 } s with | (r, v, s) => (r, { v with fence := u.fence }, s)
/-- Big endian -/
def wPl1 : PO := fun read put => bindU (read 4) fun b => bindU top fun o => put (be b) o
/-- An index of 2**31 or more is negative. -/
def wPl2 : PO := fun read put => bindU (read 4) fun b => if binint 4 b < 0 then failU (.py (.valueError "negative LONG_BINPUT argument")) else bindU top fun o => put (le b) o
/-- The stack is looked at first. -/
def wPl3 : PO := fun read put => bindU top fun o => bindU (read 4) fun b => put (le b) o
def poUse {k} {f : PO} (h : PutOpLaw k f) (b : Bytes) (u : U) := (h (ans b) show2 u 0).2 _ _ _ rfl
theorem wPo1_no : ¬PutOpLaw 1 wPo1 := fun h => absurd (congrArg ob ((poUse h [5] o1).2 3 [4] _ t1 rfl (num_le _))) (by decide +kernel)
theorem wPo2_no : ¬PutOpLaw 1 wPo2 := fun h => absurd (congrArg ob ((h no show2 oM 0).1 _ _ _ rfl)) (by decide +kernel)
theorem wPo3_no : ¬PutOpLaw 1 wPo3 := fun h => absurd (congrArg ob ((poUse h [200] o1).2 3 [4] _ t1 rfl (num_le _))) (by decide +kernel)
theorem wPo4_no : ¬PutOpLaw 1 wPo4 := fun h => absurd (congrArg ob ((poUse h [5] oM).1 (by decide))) (by decide +kernel)
theorem wPl1_no : ¬PutOpLaw 4 wPl1 := fun h => absurd (congrArg ob ((poUse h [5, 0, 0, 0] o1).2 3 [4] _ t1 rfl (num_le _))) (by decide +kernel)
theorem wPl2_no : ¬PutOpLaw 4 wPl2 := fun h => absurd (congrArg ob ((poUse h [0, 0, 0, 128] o1).2 3 [4] _ t1 rfl (num_le _))) (by decide +kernel)
theorem wPl3_no : ¬PutOpLaw 4 wPl3 := fun h => absurd (congrArg ob ((h no show2 oM 0).1 _ _ _ rfl)) (by decide +kernel)

abbrev MZ := (Nat → Nat → M Nat Unit) → M Nat Unit
/-- The index is the number of objects that the memo has. -/
def wMz1 : MZ := fun put => bindU top fun o u => put ((u.pub.memo.arr.getD []).filter Option.isSome).length o u
/-- Indices from 1 -/
def wMz2 : MZ := fun put => bindU top fun o u => put (u.pub.memo.len + 1) o u
/-- The object is popped. -/
def wMz3 : MZ := fun put => bindU pop fun o u => put u.pub.memo.len o u
/-- An object below a mark is taken. -/
def wMz4 : MZ := fun put u s => match loadMemoize put { u with fence := 0 } s with | (r, v, s) => (r, { v with fence := u.fence }, s)
/-- After `memo = {}`: a count of 2, and nothing in the memo -/
def o2 : U := { o1 with pub := { o1.pub with memo := { o1.pub.memo with len := 2 } } }
theorem wMz1_no : ¬MemoizeLaw wMz1 := fun h => absurd (congrArg ob ((h show2 o2 0).2 3 [4] ⟨rfl, by decide⟩)) (by decide +kernel)
theorem wMz2_no : ¬MemoizeLaw wMz2 := fun h => absurd (congrArg ob ((h show2 o1 0).2 3 [4] t1)) (by decide +kernel)
theorem wMz3_no : ¬MemoizeLaw wMz3 := fun h => absurd (congrArg ob ((h show2 o1 0).2 3 [4] t1)) (by decide +kernel)
theorem wMz4_no : ¬MemoizeLaw wMz4 := fun h => absurd (congrArg ob ((h show2 oM 0).1 (by decide))) (by decide +kernel)
end PyLean.Pickle.CU
