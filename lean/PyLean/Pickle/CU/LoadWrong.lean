import PyLean.Pickle.CU.Load
import PyLean.Pickle.CU.CallsWrong

/-! Wrong functions that do not have the laws of `Load.lean`. -/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω : Type}

/-- The world is the data that is left, as one number of opcodes: 1 is STOP, 2 is NONE and STOP, 3 is END, 4 a byte that is no opcode, 5 a file that raises 7, 6 is NEWTRUE and STOP, 9 a function that raises. After STOP it is 0. -/
def rdL (_ : Nat) : M Nat Bytes := fun u s => match s with
  | 1 => (.ok [46], u, 0) | 2 => (.ok [78], u, 1) | 4 => (.ok [7], u, 0) | 5 => (.error (.user 7), u, 0) | 6 => (.ok [136], u, 1) | 9 => (.ok [71], u, 1) | _ => (.error truncated, u, 0)
def LE : LEnv Nat := {
  getPers := fun p s => (if s = 8 then .error (.user 8) else .ok 70, p, s), isUnp := fun e => e = truncated, read := rdL
  run := fun n a => if n = "load_none" then push 5 else if n = "load_bool" then push (10 + a.getD 9) else failU (.user 9)
  skip := fun u s => (.ok (), u, s + 100) }
def showP (z : RU Nat Nat) : Except Exc Nat × Seen × Nat × Option Nat × Nat := (z.1, seen z.2.1, z.2.2, z.2.1.persLoad, z.2.1.proto)
abbrev LO := LEnv Nat → Nat → M Nat Nat
/-- The end of the data is truncated data, not EOFError. -/
def wLo1 : LO := fun E => load { E with isUnp := fun _ => false }
/-- What was only peeked is not read. -/
def wLo2 : LO := fun E => load { E with skip := fun u s => (.ok (), u, s) }
/-- `persistent_load` stays. -/
def wLo3 : LO := fun E f u s => let z := load E f u s; (z.1, { z.2.1 with persLoad := some 70 }, z.2.2)
/-- The stack of the last load is used on. -/
def wLo4 : LO := fun E f u s => let z := load E f u s; (z.1, { z.2.1 with stack := z.2.1.stack ++ u.stack }, z.2.2)
/-- True and False exchanged -/
def wLo5 : LO := fun E => load { E with run := fun n a => E.run n (if n = "load_bool" then a.map (1 - ·) else a) }
/-- An exception of an opcode is dropped, and the next one follows. -/
def wLo6 : LO := fun E => load { E with run := fun n a u s => match E.run n a u s with | (.error _, u, s) => (.ok (), u, s) | z => z }
/-- Without `persistent_load` it goes on. -/
def wLo7 : LO := fun E => load { E with getPers := fun p s => (.ok 70, p, s) }
def loUse {f : LO} (h : LoadLaw f) (s : Nat) (hs : s ≠ 8) := (h LE 5 (st [3]) s).2 70 newU.pub s (by simp [LE, hs]; rfl)
theorem fnN : Fn 78 "load_none" none := by unfold Fn; decide +kernel
theorem fnT : Fn 136 "load_bool" (some 1) := by unfold Fn; decide +kernel
theorem fnG : Fn 71 "load_binfloat" none := by unfold Fn; decide +kernel
theorem wLo1_no : ¬LoadLaw wLo1 := fun h => absurd (congrArg showP ((loUse h 0 (by decide) 0 _ (by decide) (.eof rfl (by decide +kernel))).1 _ _ _ rfl)) (by decide +kernel)
def loNone {f : LO} (h : LoadLaw f) := (((loUse h 2 (by decide) 1 _ (by decide) (.more (c := 78) rfl fnN rfl (.stop rfl))).2 _ _ rfl).2 _ _ rfl).2 5 [] ⟨rfl, by decide⟩
theorem wLo2_no : ¬LoadLaw wLo2 := fun h => absurd (congrArg showP (loNone h)) (by decide +kernel)
theorem wLo3_no : ¬LoadLaw wLo3 := fun h => absurd (congrArg showP (loNone h)) (by decide +kernel)
theorem wLo4_no : ¬LoadLaw wLo4 := fun h => absurd (congrArg showP (loNone h)) (by decide +kernel)
theorem wLo5_no : ¬LoadLaw wLo5 := fun h => absurd (congrArg showP ((((loUse h 6 (by decide) 1 _ (by decide) (.more (c := 136) rfl fnT rfl (.stop rfl))).2 _ _ rfl).2 _ _ rfl).2 11 [] ⟨rfl, by decide⟩)) (by decide +kernel)
theorem wLo6_no : ¬LoadLaw wLo6 := fun h => absurd (congrArg showP ((loUse h 9 (by decide) 0 _ (by decide) (.fail (c := 71) rfl fnG rfl)).1 _ _ _ rfl)) (by decide +kernel)
theorem wLo7_no : ¬LoadLaw wLo7 := fun h => absurd (congrArg showP ((h LE 5 (st [3]) 8).1 _ _ _ rfl)) (by decide +kernel)

abbrev PL := Nat → M Nat Nat
/-- The id is the answer. -/
def wPe1 : PL := fun pid u s => (.ok pid, u, s)
/-- AttributeError -/
def wPe2 : PL := fun _ => failU (.py (.named "AttributeError" "persistent_load"))
/-- The text of Lib/pickle.py -/
def wPe3 : PL := fun _ => failU (unp "unsupported persistent id encountered")
theorem wPe1_no : ¬PersistentLoadLaw wPe1 := fun h => absurd (congrArg ob (h 1 newU 0)) (by decide +kernel)
theorem wPe2_no : ¬PersistentLoadLaw wPe2 := fun h => absurd (congrArg ob (h 1 newU 0)) (by decide +kernel)
theorem wPe3_no : ¬PersistentLoadLaw wPe3 := fun h => absurd (congrArg ob (h 1 newU 0)) (by decide +kernel)

abbrev LM := M Nat Nat → String → M Nat Nat
def obR (z : RU Nat Nat) : Except Exc Nat × Seen × Nat × Bool := (z.1, seen z.2.1, z.2.2, z.2.1.running)
/-- A load inside of a load runs. -/
def wLm1 : LM := fun ld n u s => loadMethod ld n { u with running := false } s
/-- After an exception it is still running. -/
def wLm2 : LM := fun ld n u s => match loadMethod ld n u s with | (.error e, v, s) => (.error e, { v with running := true }, s) | z => z
/-- `__init__` is not asked for. -/
def wLm3 : LM := fun ld n u s => loadMethod ld n { u with read := some (u.read.getD 0) } s
/-- The name is cut. -/
def wLm4 : LM := fun ld n => loadMethod ld (cutName n)
theorem wLm1_no : ¬LoadMethodLaw wLm1 := fun h => absurd (congrArg obR (((h (failU (.user 1)) "U" { u1 with running := true } 0).2 (by decide)).1 rfl)) (by decide +kernel)
theorem wLm2_no : ¬LoadMethodLaw wLm2 := fun h => absurd (congrArg obR (((h (failU (.user 1)) "U" u1 0).2 (by decide)).2 rfl _ _ _ rfl)) (by decide +kernel)
theorem wLm3_no : ¬LoadMethodLaw wLm3 := fun h => absurd (congrArg obR ((h (failU (.user 1)) "U" newU 0).1 rfl)) (by decide +kernel)
theorem wLm4_no : ¬LoadMethodLaw wLm4 := fun h => absurd (congrArg obR ((h (failU (.user 1)) (String.ofList (List.replicate 201 'x')) newU 0).1 rfl)) (by decide +kernel)

/-- Names 1 to 4 are mapped: (1, 2) to (5, 6), (1, 3) to something that is no pair, (1, 4) to a pair that has 90, no str; the module 2 to 7, 3 to 90. The path of 60 has two parts, and its attribute raises. -/
def FE : FEnv Nat := {
  audit := fun m n p s => (if m = 99 then .error (.user 99) else .ok (), p, 1000 * s + n), nameMap := fun m n p s => (.ok (if m = 1 then (if n = 2 then some 20 else if n = 3 then some 21 else if n = 4 then some 22 else none) else none), p, s)
  importMap := fun m p s => (.ok (if m = 2 then some 7 else if m = 3 then some 90 else none), p, s), tupleOf := fun o => if o = 20 then some [5, 6] else if o = 22 then some [5, 90] else none, isText := fun o => o < 90, typeName := fun o => if o = 90 then "int" else if o = 21 then "list" else "str"
  importMod := fun m p s => (.ok (100 * m), p, s), dotted := fun n p s => (.ok (if n = 60 then [1, 2] else [n]), p, s), attrPath := fun m l p s => (if l.length = 2 ∨ l = [61] then .error (.user 61) else .ok (m + l.headD 0), p, s)
  getAttr := fun m n p s => (.ok (10000 + m + n), p, s), repr := fun o p s => (.ok (if o = 60 then "'a.b'" else "'m'"), p, s) }
def pr (n : Nat) (fix : Bool) : U := { newU with proto := n, fix := fix }
abbrev FM := FEnv Nat → Nat → Nat → M Nat Nat
/-- No audit event -/
def wFm1 : FM := fun E => findClassMethod { E with audit := fun _ _ p s => (.ok (), p, s) }
/-- Names are mapped for protocol 3 too. -/
def wFm2 : FM := fun E m n u s => findClassMethod E m n { u with proto := if u.proto = 3 then 2 else u.proto } s
/-- fix_imports is not looked at. -/
def wFm3 : FM := fun E m n u s => findClassMethod E m n { u with fix := true } s
/-- Only modules are mapped. -/
def wFm4 : FM := fun E => findClassMethod { E with nameMap := fun _ _ p s => (.ok none, p, s) }
/-- Paths with dots for each protocol -/
def wFm5 : FM := fun E m n u s => if u.proto < 4 then findClassMethod E m n { u with proto := 4 } s else findClassMethod E m n u s
/-- The exception of a path goes on without the text about the path. -/
def wFm6 : FM := fun E => findClassMethod { E with dotted := fun n p s => match E.dotted n p s with | (.ok l, z) => (.ok (l.take 1), z) | z => z, attrPath := fun m l => if l = [1] then E.attrPath m [1, 2] else E.attrPath m l }
/-- A wrong pair is passed on. -/
def wFm7 : FM := fun E => findClassMethod { E with isText := fun _ => true }
def fmMap {f : FM} (h : FindClassLaw f) (m n : Nat) (hm : m ≠ 99) := ((h FE m n (pr 2 true) 0).2 () _ _ (by simp [FE, hm]; exact ⟨rfl, rfl⟩)).2 (by decide) rfl |>.2 _ _ _ rfl
theorem wFm1_no : ¬FindClassLaw wFm1 := fun h => absurd (congrArg ob ((h FE 99 1 (pr 4 true) 0).1 (.user 99) _ _ rfl)) (by decide +kernel)
theorem wFm2_no : ¬FindClassLaw wFm2 := fun h => absurd (congrArg ob ((((h FE 1 2 (pr 3 true) 0).2 _ _ _ rfl).1 (.inl (by decide))).2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wFm3_no : ¬FindClassLaw wFm3 := fun h => absurd (congrArg ob ((((h FE 1 2 (pr 2 false) 0).2 _ _ _ rfl).1 (.inr rfl)).2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wFm4_no : ¬FindClassLaw wFm4 := fun h => absurd (congrArg ob ((((fmMap h 1 2 (by decide)).1 20 rfl).2 5 6 rfl).2 rfl rfl |>.2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wFm5_no : ¬FindClassLaw wFm5 := fun h => absurd (congrArg ob ((((h FE 1 2 (pr 3 true) 0).2 _ _ _ rfl).1 (.inl (by decide))).2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wFm6_no : ¬FindClassLaw wFm6 := fun h => absurd (congrArg ob ((((h FE 1 60 (pr 4 true) 0).2 _ _ _ rfl).1 (.inl (by decide))).2 _ _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wFm7_no : ¬FindClassLaw wFm7 := fun h => absurd (congrArg ob ((((fmMap h 1 4 (by decide)).1 22 rfl).2 5 90 rfl).1 (.inr rfl))) (by decide +kernel)

abbrev CU' := IO Nat → U → Nat → U × Nat
def obC (z : U × Nat) : Seen × Nat × UM.Memo × Option Nat × Option Nat := (seen z.1, z.2, z.1.pub.memo, z.1.pub.persAttr, z.1.persLoad)
/-- An unpickler that was used -/
def uc : U := { u1 with pub := ⟨⟨some [some 1], 1, 1, some [(9, 9)]⟩, some 3⟩, stack := [1], buffers := some 4, encoding := some "ASCII" }
/-- The buffer is not released. -/
def wCr1 : CU' := fun E => clearU { E with release := fun _ p s => (p, s) }
/-- The assigned `persistent_load` stays. -/
def wCr2 : CU' := fun E u s => let z := clearU E u s; ({ z.1 with pub := { z.1.pub with persAttr := u.pub.persAttr } }, z.2)
/-- The dict of the memo stays. -/
def wCr3 : CU' := fun E u s => let z := clearU E u s; ({ z.1 with pub := { z.1.pub with memo := { z.1.pub.memo with dict := u.pub.memo.dict } } }, z.2)
/-- The iterator of the buffers stays. -/
def wCr4 : CU' := fun E u s => let z := clearU E u s; ({ z.1 with buffers := u.buffers }, z.2)
def clUse {f : CU'} (h : ClearULaw f) := h EW uc 0 _ _ (by intro h; cases h) (by rintro _ ⟨⟩; rfl)
theorem wCr1_no : ¬ClearULaw wCr1 := fun h => absurd (congrArg obC (clUse h)) (by decide +kernel)
theorem wCr2_no : ¬ClearULaw wCr2 := fun h => absurd (congrArg obC (clUse h)) (by decide +kernel)
theorem wCr3_no : ¬ClearULaw wCr3 := fun h => absurd (congrArg obC (clUse h)) (by decide +kernel)
theorem wCr4_no : ¬ClearULaw wCr4 := fun h => absurd (congrArg obC (clUse h)) (by decide +kernel)

abbrev DE := (U → Nat → U × Nat) → U → Nat → Nat
/-- The object goes without a clear. -/
def wDe1 : DE := fun _ _ s => s
/-- It is cleared twice. -/
def wDe2 : DE := fun clr u s => (clr (clr u s).1 (clr u s).2).2
/-- It is cleared only if it has a file. -/
def wDe3 : DE := fun clr u s => if u.read = none then s else (clr u s).2
theorem wDe1_no : ¬DeallocLaw wDe1 := fun h => absurd (h (clearU EW) uc 0 _ _ rfl) (by decide +kernel)
theorem wDe2_no : ¬DeallocLaw wDe2 := fun h => absurd (h (fun u s => (u, s + 1)) uc 0 _ _ rfl) (by decide +kernel)
theorem wDe3_no : ¬DeallocLaw wDe3 := fun h => absurd (h (clearU EW) { uc with read := none } 0 _ _ rfl) (by decide +kernel)

abbrev IU := (U → Nat → U × Nat) → (Nat → M Nat Unit) → Sets Nat → Nat → Args → M Nat Unit
def obI (z : RU Nat Unit) : Except Exc Unit × Seen × Nat × UM.Memo × Bool × Bool := (z.1, seen z.2.1, z.2.2, z.2.1.pub.memo, z.2.1.fix, z.2.1.running)
/-- The file 9 raises. -/
def fileW (f : Nat) : M Nat Unit := fun u s => if f = 9 then (.error (.user 9), u, s) else (.ok (), { u with read := some f, readline := some f }, s + 1)
def SW : Sets Nat := { enc := setInputEncoding, buffers := setBuffers 0 fun o p s => (if o = 6 then .error (.user 6) else .ok (o + 1), p, s + 1) }
/-- The old content is not cleared. -/
def wNi1 : IU := fun _ => init fun u s => (u, s)
/-- fix_imports is false if it is omitted. -/
def wNi2 : IU := fun clr st S f a => init clr st S f { a with fix := some (a.fix.getD false) }
/-- UTF-8 by default -/
def wNi3 : IU := fun clr st S f a => init clr st S f { a with encoding := some (a.encoding.getD "UTF-8") }
/-- `buffers` is dropped. -/
def wNi4 : IU := fun clr st S f a => init clr st S f { a with buffers := none }
/-- After an exception it is still running. -/
def wNi5 : IU := fun clr st S f a u s => match init clr st S f a u s with | (.error e, v, s) => (.error e, { v with running := true }, s) | z => z
/-- It is not refused while it is running. -/
def wNi6 : IU := fun clr st S f a u s => init clr st S f a { u with running := false } s
/-- The memo of a new unpickler: `memo_len` is 0. -/
def wNi7 : IU := fun clr st S f a u s => match init clr st S f a u s with | (.ok (), v, s) => (.ok (), { v with pub := { v.pub with memo := { v.pub.memo with len := 0 } } }, s) | z => z
def defA : Args := {}
def niUse {f : IU} (h : InitLaw f) (a : Args) := (((h (clearU EW) fileW SW 5 a uc 0).2 rfl _ _ (by intro h; cases h) (fun _ => rfl)).2 _ _ rfl)
def niOk {f : IU} (h : InitLaw f) := ((niUse h defA "ASCII" "strict" (fun _ => rfl) (by rintro _ ⟨⟩) (fun _ => rfl) (by rintro _ ⟨⟩)).2 _ _ rfl).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩
theorem wNi1_no : ¬InitLaw wNi1 := fun h => absurd (congrArg obI (niOk h)) (by decide +kernel)
theorem wNi2_no : ¬InitLaw wNi2 := fun h => absurd (congrArg obI (niOk h)) (by decide +kernel)
theorem wNi3_no : ¬InitLaw wNi3 := fun h => absurd (congrArg obI (niOk h)) (by decide +kernel)
theorem wNi4_no : ¬InitLaw wNi4 := fun h => absurd (congrArg obI (((niUse h { buffers := some 6 } "ASCII" "strict" (fun _ => rfl) (by rintro _ ⟨⟩) (fun _ => rfl) (by rintro _ ⟨⟩)).2 _ _ rfl).1 (.user 6) _ _ rfl)) (by decide +kernel)
theorem wNi5_no : ¬InitLaw wNi5 := fun h => absurd (congrArg obI (((h (clearU EW) fileW SW 9 defA uc 0).2 rfl _ _ (by intro h; cases h) (fun _ => rfl)).1 (.user 9) _ _ rfl)) (by decide +kernel)
theorem wNi6_no : ¬InitLaw wNi6 := fun h => absurd (congrArg obI ((h (clearU EW) fileW SW 5 defA { uc with running := true } 0).1 rfl)) (by decide +kernel)
theorem wNi7_no : ¬InitLaw wNi7 := fun h => absurd (congrArg obI (niOk h)) (by decide +kernel)

abbrev ML := Sets Nat → M Nat Nat → (U → Nat → Nat) → Nat → Args → Nat → Except Exc Nat × Nat
/-- An answer that shows what `load` gets -/
def ldW : M Nat Nat := fun u s => (.ok ((if u.fix then 1 else 0) + (if u.encoding = some "ASCII" then 10 else 0) + (if u.errors = some "strict" then 100 else 0) + 1000 * u.buffers.getD 0), u, s)
def delW : U → Nat → Nat := fun _ s => s + 1000
/-- The unpickler does not go after an exception. -/
def wMl1 (g : ML) : ML := fun S ld del x a s => match g S ld (fun _ s => s) x a s with | (.error e, s) => (.error e, s) | _ => g S ld del x a s
/-- fix_imports is false if it is omitted. -/
def wMl2 (g : ML) : ML := fun S ld del x a => g S ld del x { a with fix := some (a.fix.getD false) }
/-- `buffers` is dropped. -/
def wMl3 (g : ML) : ML := fun S ld del x a => g S ld del x { a with buffers := none }
/-- 'replace' by default -/
def wMl4 (g : ML) : ML := fun S ld del x a => g S ld del x { a with errors := some (a.errors.getD "replace") }
section
variable {α : Type} {input : Nat → M Nat α} {f : ML}
def mlUse (h : ModuleLaw input f) (o : α) (v : U) (s' : Nat) (hi : input 5 newU 0 = (.ok o, v, s')) (b : Option Nat) := ((h SW ldW delW 5 { buffers := b } 0).2 o v s' hi "ASCII" "strict" (fun _ => rfl) (by rintro _ ⟨⟩) (fun _ => rfl) (by rintro _ ⟨⟩)).2 _ _ rfl
end
/-- The data 9 has no buffer. -/
def dataW (d : Nat) : M Nat Nat := setStringInput { EW with bytesOf := fun _ _ => [46], getBuf := fun o p s => (if o = 9 then .error (.user 9) else .ok 1, p, s + 1) } d
theorem wMf1_no : ¬ModuleLaw fileW (wMl1 (loadImpl fileW)) := fun h => absurd ((h SW ldW delW 9 {} 0).1 (.user 9) _ _ rfl) (by decide +kernel)
theorem wMf2_no : ¬ModuleLaw fileW (wMl2 (loadImpl fileW)) := fun h => absurd ((mlUse h () _ _ rfl none).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)
theorem wMf3_no : ¬ModuleLaw fileW (wMl3 (loadImpl fileW)) := fun h => absurd ((mlUse h () _ _ rfl (some 3)).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)
theorem wMf4_no : ¬ModuleLaw fileW (wMl4 (loadImpl fileW)) := fun h => absurd ((mlUse h () _ _ rfl none).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)
theorem wMs1_no : ¬ModuleLaw dataW (wMl1 (loadsImpl dataW)) := fun h => absurd ((h SW ldW delW 9 {} 0).1 (.user 9) _ _ rfl) (by decide +kernel)
theorem wMs2_no : ¬ModuleLaw dataW (wMl2 (loadsImpl dataW)) := fun h => absurd ((mlUse h 1 _ _ rfl none).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)
theorem wMs3_no : ¬ModuleLaw dataW (wMl3 (loadsImpl dataW)) := fun h => absurd ((mlUse h 1 _ _ rfl (some 3)).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)
theorem wMs4_no : ¬ModuleLaw dataW (wMl4 (loadsImpl dataW)) := fun h => absurd ((mlUse h 1 _ _ rfl none).2 _ _ rfl true ⟨fun _ => rfl, by rintro _ ⟨⟩⟩ _ _ _ rfl) (by decide +kernel)

/-- After `__init__`, also a second one, the count of the memo is that of a new unpickler. The calls of the file, of `iter()` and of the release change nothing in the unpickler. -/
def InitFresh : Prop := ∀ (E : IO Nat) (attr : String → Option Nat) (iter : Nat → Nat) (file : Nat) (a : Args) (u : U) (s : Nat) (v : U) (s' : Nat), (∀ h p s, (E.release h p s).1 = p) →
  init (clearU E) (fun _ => setInputStream fun n p s => (.ok (attr n), p, s)) ⟨setInputEncoding, setBuffers 0 fun o p s => (.ok (iter o), p, s)⟩ file a u s = (.ok (), v, s') → v.pub.memo.len = 0
theorem initFresh_refuted : ¬InitFresh := fun h => absurd (h EW (fun _ => some 5) id 5 defA uc 0 _ _ (fun _ _ _ => rfl) rfl) (by decide +kernel)
end PyLean.Pickle.CU
