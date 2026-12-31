import PyLean.CoreLibs.Bvl.Proofs
import PyLean.CoreLibs.Bvl.Real

/-! Functions that the laws of Bvl refuse, each with one change -/

namespace PyLean.CoreLibs.Bvl.Wrong

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op cs b8)
open PyLean.CoreLibs.Bvl.Real (Out Val R valOf)

/-- 3 and 4 are objects. -/
def s0 : R := { cur := none, mem := [], out := { tab := [.none, .bool true, .bool false, .orig 3, .orig 4] } }
def s1 : R := { s0 with cur := some (.out 1) }
abbrev W0 : World Nat Out := Real.world
/-- There is no memory for an array. -/
def W1 : World Nat Out := { W0 with alloc := fun _ _ => false }
def ii : List (Arg Nat) := [.int 5, .int 6, .int 7, .int 8, .int 9, .int 10]
def fail : List (Arg Nat) := [.obj none, .int 6, .int 7]
def conv : List (Arg Nat) := [.obj none, .conv 0, .int 7]
def seen (y : Option Nat × Cur Nat × R) : Option Val := y.1.map fun o => valOf o y.2.2
def cur3 {α β : Type} (y : α × β × R) := y.2.2.cur
def cur2 {α : Type} (y : α × R) := y.2.cur
def log3 {α β : Type} (y : α × β × R) := y.2.2.out.log
def log2 {α : Type} (y : α × R) := y.2.out.log
def refs (y : Option Nat × Cur Nat × R) := y.2.2.out.refs
def place {α β : Type} (y : α × Cur Nat × β) : T := y.2.1.f

/-! ### countformat(): '#' is counted, '[' opens nothing, the first end counts in each depth, an end that is missing is no error -/
abbrev Count := ∀ {O S : Type}, T → Char → St O S → Int × St O S
def countHash : Count := fun f e s => count_ (f.map fun c => if c = '#' then 'i' else c) e s
def countFlat : Count := fun f e s => count_ (f.map fun c => if c = '[' then 'i' else c) e s
def countFirst : Count := fun f e s => count_ (f.takeWhile (· ≠ e)) '\x00' s
def countOpen : Count := fun f e s => let y := count_ f e s; if y.1 < 0 then (0, s) else y
def countSilent : Count := fun f e s => ((count_ f e s).1, s)
theorem count_wrong1 : ¬Law { fns with count := countHash } := fun q => absurd (congrArg Prod.fst (count_eq (q.count (cs "s#") '\x00' s0))) (by decide +kernel)
theorem count_wrong2 : ¬Law { fns with count := countFlat } := fun q => absurd (congrArg Prod.fst (count_eq (q.count (cs "[ii]i") '\x00' s0))) (by decide +kernel)
theorem count_wrong3 : ¬Law { fns with count := countFirst } := fun q => absurd (congrArg Prod.fst (count_eq (q.count (cs "(i)i)") ')' s0))) (by decide +kernel)
theorem count_wrong4 : ¬Law { fns with count := countOpen } := fun q => absurd (congrArg Prod.fst (count_eq (q.count (cs "(i") '\x00' s0))) (by decide +kernel)
theorem count_wrong5 : ¬Law { fns with count := countSilent } := fun q => absurd (congrArg cur2 (count_eq (q.count (cs "(i") '\x00' s0))) (by decide +kernel)

/-! ### check_end(): ':' is not passed, the end is not read, the NUL is read, there is no exception -/
abbrev End := ∀ {O S : Type}, T → Char → St O S → Bool × T × St O S
def endColon : End := fun f e s => if at0 f = ':' then (false, f, s.setString "SystemError" (b8 "Unmatched paren in format")) else checkEnd_ f e s
def endStay : End := fun f e s => let y := checkEnd_ f e s; (y.1, if y.1 = true ∧ e ≠ '\x00' then e :: y.2.1 else y.2.1, y.2.2)
def endOver : End := fun f e s => let y := checkEnd_ f e s; (y.1, if e = '\x00' then y.2.1.tail else y.2.1, y.2.2)
def endSilent : End := fun f e s => let y := checkEnd_ f e s; (y.1, y.2.1, s)
theorem checkEnd_wrong1 : ¬Law { fns with checkEnd := endColon } := fun q => absurd (congrArg Prod.fst ((q.checkEnd (cs ":)") ')' s0 (by decide) (cs ":") (cs ")") rfl (by decide) (by decide)).1 rfl)) (by decide +kernel)
theorem checkEnd_wrong2 : ¬Law { fns with checkEnd := endStay } := fun q => absurd (congrArg (·.2.1) ((q.checkEnd (cs ")i") ')' s0 (by decide) [] (cs ")i") rfl (by decide) (by decide)).1 rfl)) (by decide +kernel)
theorem checkEnd_wrong3 : ¬Law { fns with checkEnd := endOver } := fun q => absurd (congrArg (·.2.1) ((q.checkEnd ['\x00', 'i'] '\x00' s0 (by decide) [] ['\x00', 'i'] rfl (by decide) (by decide)).1 rfl)) (by decide +kernel)
theorem checkEnd_wrong4 : ¬Law { fns with checkEnd := endSilent } := fun q => absurd (congrArg cur3 ((q.checkEnd (cs "i)") ')' s0 (by decide) [] (cs "i)") rfl (by decide) (by decide)).2 (by decide))) (by decide +kernel)

/-! ### do_ignore(): the exception is lost or is that of the last value, one value is left, the end is not read, the values see the exception -/
abbrev Ignore := ∀ {O S : Type}, World O S → Cur O → Char → Nat → St O S → Cur O × St O S
def ignoreLost : Ignore := fun W c e n s => let y := ignore_ W (mk_ W) c e n s; (y.1, y.2.clear)
def ignoreLast : Ignore := fun W c e n s => if n = 1 then let (_, c, s) := mk_ W c s; let (_, f, s) := checkEnd_ c.f e s; ({ c with f := f }, s) else ignore_ W (mk_ W) c e n s
def ignoreShort : Ignore := fun W c e n s => ignore_ W (mk_ W) c e (n - 1) s
def ignoreEnd : Ignore := fun W c e n s => let y := ignore_ W (mk_ W) c e n s; ({ y.1 with f := e :: y.1.f }, y.2)
def ignoreSeen : Ignore := fun W c e n s => ignore_ W (fun c s => mk_ W c { s with cur := some (.new "X" []) }) c e n s
theorem ignore_wrong1 : ¬Law { fns with ignore := ignoreLost } := fun q => absurd (congrArg cur2 (ignore_eq W0 (fun _ _ => rfl) (fun _ _ _ => rfl) (q.ignore W0 ⟨cs "i)", ii⟩ ')' 1 s1))) (by decide +kernel)
theorem ignore_wrong2 : ¬Law { fns with ignore := ignoreLast } := fun q => absurd (congrArg cur2 (ignore_eq W0 (fun _ _ => rfl) (fun _ _ _ => rfl) (q.ignore W0 ⟨cs "?)", []⟩ ')' 1 s1))) (by decide +kernel)
theorem ignore_wrong3 : ¬Law { fns with ignore := ignoreShort } := fun q => absurd (congrArg (·.1.f) (ignore_eq W0 (fun _ _ => rfl) (fun _ _ _ => rfl) (q.ignore W0 ⟨cs "ii)", ii⟩ ')' 2 s1))) (by decide +kernel)
theorem ignore_wrong4 : ¬Law { fns with ignore := ignoreEnd } := fun q => absurd (congrArg (·.1.f) (ignore_eq W0 (fun _ _ => rfl) (fun _ _ _ => rfl) (q.ignore W0 ⟨cs "i)", ii⟩ ')' 1 s1))) (by decide +kernel)
theorem ignore_wrong5 : ¬Law { fns with ignore := ignoreSeen } := fun q => absurd (congrArg log2 (ignore_eq W0 (fun _ _ => rfl) (fun _ _ _ => rfl) (q.ignore W0 ⟨cs "O&)", conv.tail⟩ ')' 1 s1))) (by decide +kernel)

/-! ### do_mktuple(), do_mklist(), do_mkstack(), do_mkdict(): the other type is made, one value is left, the exception is lost, a failure leaves the format where it was, the check of the end is dropped -/
abbrev Seq := ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Option O × Cur O × St O S
def short (g : Seq) : Seq := fun W c e n s => g W c e (n - 1) s
def lost (g : Seq) : Seq := fun W c e n s => let y := g W c e n s; if y.1.isNone = true then (none, y.2.1, y.2.2.clear) else y
def stays (g : Seq) : Seq := fun W c e n s => let y := g W c e n s; if y.1.isNone = true then (none, c, y.2.2) else y
def anyEnd (g : Seq) : Seq := fun W c e n s => g W { c with f := c.f.map fun x => if isClose x then e else x } e n s
def asTuple : Seq := fun W => tuple_ W (mk_ W)
def asList : Seq := fun W => list_ W (mk_ W)
def asDict : Seq := fun W => dict_ W (mk_ W)
theorem tuple_wrong1 : ¬Law { fns with tuple := asList } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.tuple W0 ⟨cs "ii)", ii⟩ ')' 2 s0))) (by decide +kernel)
theorem tuple_wrong2 : ¬Law { fns with tuple := short @asTuple } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.tuple W0 ⟨cs "ii)", ii⟩ ')' 2 s0))) (by decide +kernel)
theorem tuple_wrong3 : ¬Law { fns with tuple := lost @asTuple } := fun q => absurd (congrArg cur3 (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.tuple W0 ⟨cs "Oi)", fail⟩ ')' 2 s0))) (by decide +kernel)
theorem tuple_wrong4 : ¬Law { fns with tuple := stays @asTuple } := fun q => absurd (congrArg place (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.tuple W0 ⟨cs "Oi)", fail⟩ ')' 2 s0))) (by decide +kernel)
theorem tuple_wrong5 : ¬Law { fns with tuple := anyEnd @asTuple } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.tuple W0 ⟨cs "ii}", ii⟩ ')' 2 s0))) (by decide +kernel)
theorem list_wrong1 : ¬Law { fns with list := asTuple } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.list W0 ⟨cs "ii]", ii⟩ ']' 2 s0))) (by decide +kernel)
theorem list_wrong2 : ¬Law { fns with list := short @asList } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.list W0 ⟨cs "ii]", ii⟩ ']' 2 s0))) (by decide +kernel)
theorem list_wrong3 : ¬Law { fns with list := lost @asList } := fun q => absurd (congrArg cur3 (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.list W0 ⟨cs "Oi]", fail⟩ ']' 2 s0))) (by decide +kernel)
theorem list_wrong4 : ¬Law { fns with list := stays @asList } := fun q => absurd (congrArg place (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.list W0 ⟨cs "Oi]", fail⟩ ']' 2 s0))) (by decide +kernel)
theorem list_wrong5 : ¬Law { fns with list := anyEnd @asList } := fun q => absurd (congrArg seen (seq_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.list W0 ⟨cs "ii}", ii⟩ ']' 2 s0))) (by decide +kernel)
abbrev Stack := ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Bool × Cur O × St O S
def stack0 : Stack := fun W => stack_ W (mk_ W)
def stackShort : Stack := fun W c e n s => stack0 W c e (n - 1) s
def stackLost : Stack := fun W c e n s => let y := stack0 W c e n s; if y.1 = false then (false, y.2.1, y.2.2.clear) else y
def stackStays : Stack := fun W c e n s => let y := stack0 W c e n s; if y.1 = false then (false, c, y.2.2) else y
def stackFirst : Stack := fun W c e n s => let y := stack0 W c e n s; (y.1, y.2.1, y.2.2.put 1 (y.2.2.get 0))
theorem stack_wrong1 : ¬Law { fns with stack := stackShort } := fun q => absurd (congrArg place (stack_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ((q.stack W0 ⟨cs "ii)", ii⟩ ')' 2 s0).2 2 rfl))) (by decide +kernel)
theorem stack_wrong2 : ¬Law { fns with stack := stackLost } := fun q => absurd (congrArg cur3 (stack_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ((q.stack W0 ⟨cs "Oi)", fail⟩ ')' 2 s0).2 2 rfl))) (by decide +kernel)
theorem stack_wrong3 : ¬Law { fns with stack := stackStays } := fun q => absurd (congrArg place (stack_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ((q.stack W0 ⟨cs "Oi)", fail⟩ ')' 2 s0).2 2 rfl))) (by decide +kernel)
theorem stack_wrong4 : ¬Law { fns with stack := stackFirst } := fun q => absurd (congrArg (·.2.2.get 1) (stack_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ((q.stack W0 ⟨cs "ii)", ii⟩ ')' 2 s0).2 2 rfl))) (by decide +kernel)
/-- The value is the key; an odd number of values passes. -/
def dictSwap : Seq := fun W => dict_ { W with setItem := fun d k v => W.setItem d v k } (mk_ W)
def dictOdd : Seq := fun W c e n s => if n % 2 = 1 then dict_ W (mk_ W) c e (n - 1) s else dict_ W (mk_ W) c e n s
theorem dict_wrong1 : ¬Law { fns with dict := dictSwap } := fun q => absurd (congrArg seen (dict_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.dict W0 ⟨cs "ii}", ii⟩ '}' 2 s0))) (by decide +kernel)
theorem dict_wrong2 : ¬Law { fns with dict := dictOdd } := fun q => absurd (congrArg cur3 (dict_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.dict W0 ⟨cs "iii}", ii⟩ '}' 3 s0))) (by decide +kernel)
theorem dict_wrong3 : ¬Law { fns with dict := lost @asDict } := fun q => absurd (congrArg cur3 (dict_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.dict W0 ⟨cs "Oi}", fail⟩ '}' 2 s0))) (by decide +kernel)
theorem dict_wrong4 : ¬Law { fns with dict := stays @asDict } := fun q => absurd (congrArg place (dict_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.dict W0 ⟨cs "Oi}", fail⟩ '}' 2 s0))) (by decide +kernel)
theorem dict_wrong5 : ¬Law { fns with dict := asList } := fun q => absurd (congrArg seen (dict_eq W0 ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (q.dict W0 ⟨cs "ii}", ii⟩ '}' 2 s0))) (by decide +kernel)

/-! ### do_mkvalue(): each has one unit wrong. -/
abbrev Value := ∀ {O S : Type}, World O S → Cur O → St O S → Option O × Cur O × St O S
/-- The unit a is read as b. -/
def as (a b : Char) : Value := fun W c s => if at0 c.f = a then mk_ W { c with f := b :: c.f.tail } s else mk_ W c s
/-- A NULL text is NULL; the length behind '#' is not used; a NULL object replaces the exception; the converter gets 0; a double is 0; the parts of a complex are exchanged; brackets of a list make a tuple; a separator is no unit; an unknown unit is passed. -/
def nullText : Value := fun W c s => match c with | ⟨'s' :: f, .str none :: va⟩ => (none, ⟨f, va⟩, s) | c => mk_ W c s
def noLength : Value := fun W c s => match c with | ⟨'s' :: '#' :: f, a :: _ :: va⟩ => mk_ W ⟨'s' :: '#' :: f, a :: .int (-1) :: va⟩ s | c => mk_ W c s
def nullObject : Value := fun W c s => match c with | ⟨'O' :: _, .obj none :: _⟩ => mk_ W c s.clear | c => mk_ W c s
def noArg : Value := fun W c s => match c with | ⟨'O' :: '&' :: f, a :: _ :: va⟩ => mk_ W ⟨'O' :: '&' :: f, a :: .int 0 :: va⟩ s | c => mk_ W c s
def noFloat : Value := fun W c s => match c with | ⟨'d' :: f, _ :: va⟩ => mk_ W ⟨'d' :: f, .flt (F64.ofBits 0) :: va⟩ s | c => mk_ W c s
def swapped : Value := fun W c s => match c with | ⟨'D' :: f, .cplx x y :: va⟩ => mk_ W ⟨'D' :: f, .cplx y x :: va⟩ s | c => mk_ W c s
def brackets : Value := fun W c s => mk_ W { c with f := c.f.map fun x => if x = '[' then '(' else if x = ']' then ')' else x } s
def noSeparator : Value := as ',' '?'
def unknown : Value := fun W c s => if at0 c.f = '?' then mk_ W { c with f := c.f.tail } s else mk_ W c s
def pi2 : F64 := F64.ofBits 4607182418800017408
theorem value_wrong1 : ¬Law { fns with value := nullText } := fun q => absurd (congrArg Prod.fst ((q.value W0 ⟨cs "s", [.str none]⟩ s0).utf8 (by decide) none [] rfl |>.1 (by decide) |>.1 rfl)) (by decide +kernel)
theorem value_wrong2 : ¬Law { fns with value := noLength } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "s#", [.str (some [97, 98, 0]), .int 1]⟩ s0).utf8 (by decide) (some [97, 98, 0]) [.int 1] rfl |>.2 [] rfl 1 [] rfl (by decide) (by decide) |>.2 _ rfl |>.2 (by decide)))) (by decide +kernel)
theorem value_wrong3 : ¬Law { fns with value := nullObject } := fun q => absurd (congrArg cur3 (((q.value W0 ⟨cs "O", [.obj none]⟩ s1).object (by decide) (by decide) none [] rfl).2 rfl |>.1 (by decide))) (by decide +kernel)
theorem value_wrong4 : ¬Law { fns with value := noArg } := fun q => absurd (congrArg log3 ((q.value W0 ⟨cs "O&", [.conv 0, .int 7]⟩ s0).convert (by decide) [] rfl 0 7 [] rfl)) (by decide +kernel)
theorem value_wrong5 : ¬Law { fns with value := noFloat } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "d", [.flt pi2]⟩ s0).float (.inr rfl) pi2 [] rfl))) (by decide +kernel)
theorem value_wrong6 : ¬Law { fns with value := swapped } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "D", [.cplx pi2 (F64.ofBits 0)]⟩ s0).complex rfl pi2 (F64.ofBits 0) [] rfl))) (by decide +kernel)
theorem value_wrong7 : ¬Law { fns with value := brackets } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs "[i]", ii⟩ s0).list rfl 1 s0 (by decide +kernel))) (by decide +kernel)
theorem value_wrong8 : ¬Law { fns with value := noSeparator } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs ",i", ii⟩ s0).separator (by decide))) (by decide +kernel)
theorem value_wrong9 : ¬Law { fns with value := unknown } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs "?i", ii⟩ s0).other (by decide))) (by decide +kernel)
theorem value_wrong10 : ¬Law { fns with value := as 'N' 'O' } := fun q => absurd (congrArg refs ((q.value W0 ⟨cs "N", [.obj (some 3)]⟩ s0).object (by decide) (by decide) _ [] rfl |>.1 3 rfl)) (by decide +kernel)
theorem value_wrong11 : ¬Law { fns with value := as 'O' 'N' } := fun q => absurd (congrArg refs ((q.value W0 ⟨cs "O", [.obj (some 3)]⟩ s0).object (by decide) (by decide) _ [] rfl |>.1 3 rfl)) (by decide +kernel)
theorem value_wrong12 : ¬Law { fns with value := as 'y' 's' } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "y", [.str (some [97, 0])]⟩ s0).bytes rfl (some [97, 0]) [] rfl |>.1 (by decide) |>.2 _ rfl [97] ⟨[0], rfl⟩ (by decide) (.inr ⟨[], rfl⟩) |>.2 (.inr (by decide))))) (by decide +kernel)
theorem value_wrong13 : ¬Law { fns with value := as 'p' 'i' } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs "p", [.int 5]⟩ s0).bool rfl 5 [] rfl (by decide) (by decide))) (by decide +kernel)
theorem value_wrong14 : ¬Law { fns with value := as 'C' 'c' } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "C", [.int 97]⟩ s0).ordinal rfl 97 [] rfl (by decide) (by decide)))) (by decide +kernel)
theorem value_wrong15 : ¬Law { fns with value := as 'c' 'C' } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "c", [.int 97]⟩ s0).char rfl 97 [] rfl))) (by decide +kernel)
theorem value_wrong16 : ¬Law { fns with value := as '(' '[' } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs "(i]", ii⟩ s0).tuple rfl (-1) (s0.setString "SystemError" (b8 "unmatched paren in format")) (by rfl))) (by decide +kernel)
theorem value_wrong17 : ¬Law { fns with value := as '{' '[' } := fun q => absurd (congrArg seen ((q.value W0 ⟨cs "{ii}", ii⟩ s0).dict rfl 2 s0 (by decide +kernel))) (by decide +kernel)
theorem value_wrong18 : ¬Law { fns with value := as 'u' 'y' } := fun q => absurd (congrArg seen (made_eq ((q.value W0 ⟨cs "u", [.wide (some [97, 0])]⟩ s0).wide rfl (some [97, 0]) [] rfl |>.1 (by decide) |>.2 _ rfl [97] ⟨[0], rfl⟩ (by decide) (.inr ⟨[], rfl⟩) |>.2 (.inl rfl)))) (by decide +kernel)
/-- 'H' is an int with a sign. -/
theorem value_wrong19 : ¬Law { fns with value := as 'H' 'i' } := fun q => by
  obtain ⟨m, h1, _, _, h2⟩ := (q.value W0 ⟨cs "H", [.int (-1)]⟩ s0).int ('H', 32, 0) (by decide) rfl (-1) [] rfl
  have h3 := congrArg seen (made_eq h2)
  have h4 : seen (as 'H' 'i' W0 ⟨cs "H", [.int (-1)]⟩ s0) = some (.int (-1)) := by decide +kernel
  have h5 : some (Val.int (-1)) = some (Val.int m) := h4.symm.trans h3
  injection h5 with h5; injection h5 with h5; dsimp only at h1; omega
/-- 'l' has 32 bits. -/
theorem value_wrong20 : ¬Law { fns with value := as 'l' 'i' } := fun q => by
  obtain ⟨m, _, _, h1, h2⟩ := (q.value W0 ⟨cs "l", [.int 4294967296]⟩ s0).int ('l', 64, -9223372036854775808) (by decide) rfl 4294967296 [] rfl
  have h3 := congrArg seen (made_eq h2)
  have h4 : seen (as 'l' 'i' W0 ⟨cs "l", [.int 4294967296]⟩ s0) = some (.int 0) := by decide +kernel
  have h5 : some (Val.int 0) = some (Val.int m) := h4.symm.trans h3
  injection h5 with h5; injection h5 with h5; dsimp only at h1; omega

/-! ### Py_BuildValue() and its relatives: one value is in a tuple, an empty format gives an empty tuple, a format that cannot be counted is read, only the first of more values is made -/
abbrev Build := ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
def always : Build := fun W f va s => let (n, s) := count_ f '\x00' s; if n = 1 then let (v, _, s) := tuple_ W (mk_ W) ⟨f, va⟩ '\x00' n s; (v, s) else vaBuild_ W f va s
def emptyTuple : Build := fun W f va s => let (n, s) := count_ f '\x00' s; if n = 0 then let (v, _, s) := tuple_ W (mk_ W) ⟨f, va⟩ '\x00' n s; (v, s) else vaBuild_ W f va s
def reads : Build := fun W f va s => if (count_ f '\x00' s).1 < 0 then let (v, _, s) := mk_ W ⟨f, va⟩ s; (v, s) else vaBuild_ W f va s
def first : Build := fun W f va s => if (count_ f '\x00' s).1 < 1 then vaBuild_ W f va s else let (v, _, s) := mk_ W ⟨f, va⟩ s; (v, s)
def seen2 (y : Option Nat × R) : Option Val := y.1.map fun o => valOf o y.2
theorem build_wrong1 : ¬Law { fns with build := always } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.build W0 (cs "i") ii s0))) (by decide +kernel)
theorem build_wrong2 : ¬Law { fns with build := emptyTuple } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.build W0 (cs "") ii s0))) (by decide +kernel)
theorem build_wrong3 : ¬Law { fns with build := reads } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.build W0 (cs "i(") ii s0))) (by decide +kernel)
theorem build_wrong4 : ¬Law { fns with build := first } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.build W0 (cs "ii") ii s0))) (by decide +kernel)
theorem buildSizeT_wrong1 : ¬Law { fns with buildSizeT := always } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.buildSizeT W0 (cs "i") ii s0))) (by decide +kernel)
theorem buildSizeT_wrong2 : ¬Law { fns with buildSizeT := emptyTuple } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.buildSizeT W0 (cs "") ii s0))) (by decide +kernel)
theorem buildSizeT_wrong3 : ¬Law { fns with buildSizeT := reads } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.buildSizeT W0 (cs "i(") ii s0))) (by decide +kernel)
theorem buildSizeT_wrong4 : ¬Law { fns with buildSizeT := first } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.buildSizeT W0 (cs "ii") ii s0))) (by decide +kernel)
theorem va_wrong1 : ¬Law { fns with va := always } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.va W0 (cs "i") ii s0))) (by decide +kernel)
theorem va_wrong2 : ¬Law { fns with va := emptyTuple } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.va W0 (cs "") ii s0))) (by decide +kernel)
theorem va_wrong3 : ¬Law { fns with va := reads } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.va W0 (cs "i(") ii s0))) (by decide +kernel)
theorem va_wrong4 : ¬Law { fns with va := first } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.va W0 (cs "ii") ii s0))) (by decide +kernel)
theorem vaSizeT_wrong1 : ¬Law { fns with vaSizeT := always } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaSizeT W0 (cs "i") ii s0))) (by decide +kernel)
theorem vaSizeT_wrong2 : ¬Law { fns with vaSizeT := emptyTuple } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaSizeT W0 (cs "") ii s0))) (by decide +kernel)
theorem vaSizeT_wrong3 : ¬Law { fns with vaSizeT := reads } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaSizeT W0 (cs "i(") ii s0))) (by decide +kernel)
theorem vaSizeT_wrong4 : ¬Law { fns with vaSizeT := first } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaSizeT W0 (cs "ii") ii s0))) (by decide +kernel)
theorem vaBuild_wrong1 : ¬Law { fns with vaBuild := always } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaBuild W0 (cs "i") ii s0))) (by decide +kernel)
theorem vaBuild_wrong2 : ¬Law { fns with vaBuild := emptyTuple } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaBuild W0 (cs "") ii s0))) (by decide +kernel)
theorem vaBuild_wrong3 : ¬Law { fns with vaBuild := reads } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaBuild W0 (cs "i(") ii s0))) (by decide +kernel)
theorem vaBuild_wrong4 : ¬Law { fns with vaBuild := first } := fun q => absurd (congrArg seen2 (build_eq W0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaBuild W0 (cs "ii") ii s0))) (by decide +kernel)

/-! ### _Py_VaBuildStack(): a full array is not used, the number is written after a failure, memory is not asked, the number is the length of the array, an empty format gives NULL -/
abbrev VaStack := ∀ {O S : Type}, World O S → Int → T → List (Arg O) → St O S → Ptr × Option Int × St O S
def full : VaStack := fun W len f va s => vaStack_ W (len - 1) f va s
def writes : VaStack := fun W len f va s => let y := vaStack_ W len f va s; (y.1, some (y.2.1.getD 0), y.2.2)
def noMemory : VaStack := fun W len f va s => vaStack_ { W with alloc := fun _ _ => true } len f va s
def whole : VaStack := fun W len f va s => let y := vaStack_ W len f va s; (y.1, y.2.1.map fun n => if 0 < n then len else n, y.2.2)
def nullEmpty : VaStack := fun W len f va s => if (count_ f '\x00' s).1 = 0 then (.null, some 0, s) else vaStack_ W len f va s
theorem vaStack_wrong1 : ¬Law { fns with vaStack := full } := fun q => absurd (congrArg Prod.fst (vaStack_eq W0 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaStack W0 2 (cs "ii") ii s0))) (by decide +kernel)
theorem vaStack_wrong2 : ¬Law { fns with vaStack := writes } := fun q => absurd (congrArg (·.2.1) (vaStack_eq W0 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaStack W0 2 (cs "Oi") fail s0))) (by decide +kernel)
theorem vaStack_wrong3 : ¬Law { fns with vaStack := noMemory } := fun q => absurd (congrArg Prod.fst (vaStack_eq W1 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaStack W1 1 (cs "ii") ii s0))) (by decide +kernel)
theorem vaStack_wrong4 : ¬Law { fns with vaStack := whole } := fun q => absurd (congrArg (·.2.1) (vaStack_eq W0 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaStack W0 5 (cs "ii") ii s0))) (by decide +kernel)
theorem vaStack_wrong5 : ¬Law { fns with vaStack := nullEmpty } := fun q => absurd (congrArg Prod.fst (vaStack_eq W0 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (q.vaStack W0 5 (cs "") ii s0))) (by decide +kernel)

end PyLean.CoreLibs.Bvl.Wrong
