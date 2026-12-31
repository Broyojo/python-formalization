import PyLean.CoreLibs.Gkw.FastProofs
import PyLean.CoreLibs.Gkw.Real

/-! Functions that a person could write in the place of these of Python/getargs.c, and that the laws refuse; before them some ordinary calls. The world is that of the difftest. -/

namespace PyLean.CoreLibs.Gkw.Wrong

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gkw
open PyLean.CoreLibs.Gta.Real (Val Out R)
open PyLean.CoreLibs.Gkw.Real (world)

abbrev X : Gkw.World Nat Out := world {}
/-- Memory is short. -/
abbrev Xm : Gkw.World Nat Out := { X with toWorld := { X.toWorld with alloc := fun _ _ => false }, roomTuple := fun _ s => (.error (.new "MemoryError" []), s), newStr := fun _ s => (.error (.new "MemoryError" []), s) }
/-- The str 17 is the shared 'b'. -/
abbrev Xi : Gkw.World Nat Out := world { interned := [17] }
/-- 0 is None; 1 and 2 ints; 3 to 6 the strs 'a', 'b', 'c' and 'bad'; 7 to 9 tuples of arguments; 10 to 12 dicts; 13 to 15 names of keywords; 16 a dict with a key that is no str; 17 another 'b'; 18 an empty dict; 19 'count'; 20 'coun';
21 its dict; 22 names of which one is there twice; 23 the names (a, count); 24 an int as a name -/
def tab : List Val := [.none, .int 5, .int 300, .str none [97], .str none [98], .str none [99], .str none [98, 97, 100], .tup none [1, 2], .tup none [1], .tup none [], .dict none [(3, 1)], .dict none [(4, 2)], .dict none [(4, 2), (6, 1)],
  .tup none [4], .tup none [4, 6], .tup none [6], .dict none [(1, 1)], .str none [98], .dict none [], .str none [99, 111, 117, 110, 116], .str none [99, 111, 117, 110], .dict none [(20, 1)], .tup none [17, 4], .tup none [3, 19], .tup none [1]]
def s0 : R := { cur := none, mem := [], out := { tab := tab } }
def ab : List T := [['a'], ['b']]
/-- The first parameter has no name. -/
def xb : List T := [[], ['b']]
def ii : T := cs "ii:f"
def io : T := cs "i|i:f"
def va : List (VA Nat) := [.adr 1, .adr 2]
def R0 (f : T) (l : List T) : Reg Nat := ⟨[(1, ⟨some f, l, none, none, false, false, 0, 0, 0, none, none⟩)], none⟩
/-- A parser that was used -/
def R1 : Reg Nat := (parserInit_ X 1 s0 (R0 io xb)).2.2
def Rn : Reg Nat := ⟨[(1, ⟨none, xb, some ['g'], none, false, false, 0, 0, 0, some 13, none⟩)], none⟩
def R2 : Reg Nat := (parserInit_ X 2 s0 ⟨(2, ⟨none, xb, some ['g'], none, false, false, 0, 0, 0, some 13, none⟩) :: R1.mem, R1.head⟩).2.2
instance closed : ∀ (f : T) (l : Nat), Decidable (Closed f l)
  | [], l => inferInstanceAs (Decidable (l = 0))
  | c :: f, l => by unfold Closed; have := closed f; infer_instance
instance (f : T) : Decidable (Plainly f) := inferInstanceAs (Decidable (∀ c ∈ f.takeWhile (fun c => c ≠ ':' ∧ c ≠ ';'), c.toNat < 128))
instance (f : T) : Decidable (Proper f) := inferInstanceAs (Decidable (_ ∧ _))
theorem all_some {f : T} (h : Proper f) : ∀ g, some f = some g → Proper g := fun _ q => by cases q; exact h
theorem kwtuple_only {W : Gkw.World Nat Out} {l : List T} {total pos : Nat} {s : R} {y : Option Nat × R} (h : Call (W.roomTuple (total - pos) s) (fun s' => y = (none, s')) fun _ s' => Names W y ((l.drop pos).take (total - pos)) [] s') : y = newKwtuple_ W l total pos s := by
  rw [call_iff] at h; unfold newKwtuple_
  rcases q : W.roomTuple (total - pos) s with ⟨e | o, s'⟩ <;> rw [q] at h
  · exact h
  · exact (names_iff ..).1 h
theorem format_only (format : T) (total npos : Nat) (s : R) (y : Option (Option T × Option T × Nat × Nat) × R) (h : FormatFrom format total npos y total 0 format none none s) : y = parseFormat_ format total npos s := by rw [parseFormat_eq]; exact (format_iff ..).1 h
instance linked (R : Reg Nat) : ∀ (l : List Nat) (h : Option Nat), Decidable (Linked R h l)
  | [], h => inferInstanceAs (Decidable (h = none))
  | p :: l, h => by unfold Linked; have := linked R l; infer_instance
def seen (y : Bool × R) : Bool × Option (Exc Nat) × List (Nat × Cell Nat) := (y.1, y.2.cur, y.2.mem)

/-- `PyArg_ParseTupleAndKeywords((5,), {'b': 300}, "ii:f", {"a", "b", NULL}, &x, &y)` -/
theorem example_both : (parseTupleAndKeywords_ X (some 8) (some 11) (some ii) (some ab) va s0).1 = true ∧ (parseTupleAndKeywords_ X (some 7) none (some ii) (some ab) va s0).1 = true := by decide +kernel
theorem example_missing : (parseTupleAndKeywords_ X (some 8) none (some ii) (some ab) va s0).2.cur = some (.new "TypeError" (cs "f() missing required argument 'b' (pos 2)")) := by decide +kernel
/-- The second argument is optional: it may be left out. -/
theorem example_optional : (parseTupleAndKeywords_ X (some 8) none (some io) (some ab) va s0).1 = true := by decide +kernel
theorem example_twice : (parseTupleAndKeywords_ X (some 8) (some 10) (some io) (some ab) va s0).2.cur = some (.new "TypeError" (cs "argument for f() given by name ('a') and position (1)")) := by decide +kernel
theorem example_most : (parseTupleAndKeywords_ X (some 7) (some 11) (some ii) (some ab) va s0).2.cur = some (.new "TypeError" (cs "f() takes at most 2 arguments (3 given)")) := by decide +kernel
theorem example_unknown : (parseTupleAndKeywords_ X (some 8) (some 21) (some io) (some [['a'], cs "count"]) va s0).2.cur = some (.new "TypeError" (cs "f() got an unexpected keyword argument 'coun'. Did you mean 'count'?")) := by decide +kernel
/-- The same call with a parser, and with the names in a tuple -/
theorem example_fast : (parseTupleAndKeywordsFast_ X (some 8) (some 11) (some 1) va s0 (R0 ii ab)).1 = true ∧ (parseStackAndKeywords_ X [1, 2] 1 (some 13) (some 1) va s0 (R0 ii ab)).1 = true := by decide +kernel
/-- `def f(a, /, b=None)`, called as f(5, b=300) and as f(5): the array has the two arguments, and NULL for the one that is left out. -/
theorem example_unpack : (let y := unpackKeywords_ X (some [1, 2]) 1 none (some 13) (some 1) 1 2 0 false [] s0 (R0 io xb); (y.1, y.2.1)) = (.buf, [(1, some 2), (0, some 1)]) ∧
    (unpackKeywords_ X (some [1]) 1 none none (some 1) 1 2 0 false [] s0 (R0 io xb)).1 = .args := by decide +kernel

theorem skip_wrong1 : ¬Law { fns with skip := fun f va => (skip_ f va).map fun p => (p.1, va) } := fun q => absurd (congrArg (fun r => r.toOption.map (fun p => (p.1, p.2.length))) (q.skip (cs "ii") va 9 (by decide) (by decide))) (by decide +kernel)
theorem skip_wrong2 : ¬Law { fns with skip := fun f va => if f.take 3 = cs "es#" then .ok (f.drop 2, va.drop 2) else skip_ f va } := fun q => absurd (congrArg (fun r => r.toOption.map (fun p => (p.1, p.2.length))) (q.skip (cs "es#") [.adr 1, .adr 2, .adr 3, (.adr 4 : VA Nat)] 9 (by decide) (by decide))) (by decide +kernel)
theorem skip_wrong3 : ¬Law { fns with skip := fun f va => skipOne_ f va } := fun q => absurd (congrArg (fun r => r.toOption.map (fun p => (p.1, p.2.length))) (q.skip (cs "(ii)i") va 9 (by decide) (by decide))) (by decide +kernel)
theorem skip_wrong4 : ¬Law { fns with skip := fun f va => match skip_ f va with | .ok r => .ok r | .error _ => .error "impossible<bad format char>" } := fun q => absurd (congrArg (fun r => match r with | .ok _ => "" | .error m => m) (q.skip (cs "(i") va 9 (by decide) (by decide))) (by decide +kernel)
theorem scan_wrong1 : ¬Law { fns with scan := fun l s => (some (l.length, 0), s) } := fun q => absurd ((q.scan xb s0).2 (by decide)) (by decide +kernel)
theorem scan_wrong2 : ¬Law { fns with scan := fun l s => (some (l.length, (l.filter (· = [])).length), s) } := fun q => absurd ((q.scan [['a'], []] s0).1 (by decide)) (by decide +kernel)
theorem scan_wrong3 : ¬Law { fns with scan := fun l s => match scanKeywords_ l s with | (none, s) => (none, sys "Empty parameter name after $" s) | r => r } := fun q => absurd ((q.scan [['a'], []] s0).1 (by decide)) (by decide +kernel)
theorem scan_wrong4 : ¬Law { fns with scan := fun l s => if l = [] then (none, sys "Empty keyword parameter name" s) else scanKeywords_ l s } := fun q => absurd ((q.scan [] s0).2 (by decide)) (by decide +kernel)
theorem kwtuple_wrong1 : ¬Law { fns with kwtuple := fun W l t _ s => newKwtuple_ W l t 0 s } := fun q => absurd (kwtuple_only (q.kwtuple X xb 2 1 s0)) (by decide +kernel)
theorem kwtuple_wrong2 : ¬Law { fns with kwtuple := fun W l t p s => newKwtuple_ W l.reverse t p s } := fun q => absurd (kwtuple_only (q.kwtuple X ab 2 0 s0)) (by decide +kernel)
theorem kwtuple_wrong3 : ¬Law { fns with kwtuple := fun W l t p s => ((newKwtuple_ W l t p s).1, s) } := fun q => absurd (kwtuple_only (q.kwtuple Xm ab 2 0 s0)) (by decide +kernel)
theorem kwtuple_wrong4 : ¬Law { fns with kwtuple := fun W l t p s => newKwtuple_ { W with intern := fun o s => (o, s) } l t p s } := fun q => absurd (kwtuple_only (q.kwtuple Xi ab 2 0 s0)) (by decide +kernel)
theorem findStr_wrong1 : ¬Law { fns with findStr := fun _ _ _ _ k => k.head? } := fun q => absurd ((q.findStr X ['b'] s0 [6, 4] [1, 2]).1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem findStr_wrong2 : ¬Law { fns with findStr := fun W key s names k => (findStr_ W key s names k).map fun _ => W.none } := fun q => absurd ((q.findStr X ['b'] s0 [6, 4] [1, 2]).1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem findStr_wrong3 : ¬Law { fns with findStr := fun W key s names k => findStr_ W key s names.reverse k.reverse } := fun q => absurd ((q.findStr X ['b'] s0 [6, 4, 17] [1, 2, 3]).1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem findStr_wrong4 : ¬Law { fns with findStr := fun W key s names k => (findStr_ W key s names k).or (some W.none) } := fun q => absurd ((q.findStr X ['b'] s0 [6] [1]).2 (by decide)) (by decide +kernel)
theorem strange_wrong1 : ¬Law { fns with strange := fun W d n t _ s => errorUnexpected_ W d n t none s } := fun q => absurd ((strange_iff X _ _ _ _ _).1 ((q.strange X (some 12) none 13 (some ['f']) s0).1 _ rfl)) (by decide +kernel)
theorem strange_wrong2 : ¬Law { fns with strange := fun W d _ t f s => errorUnexpected_ W d none t f s } := fun q => absurd ((strange_iff X _ _ _ _ _).1 ((q.strange X none (some 14) 13 (some ['f']) s0).2 _ rfl rfl)) (by decide +kernel)
theorem strange_wrong3 : ¬Law { fns with strange := fun W d n t f s => errorUnexpected_ { W with suggest := fun _ _ s => (.ok none, s) } d n t f s } := fun q => absurd ((strange_iff X _ _ _ _ _).1 ((q.strange X (some 21) none 23 (some ['f']) s0).1 _ rfl)) (by decide +kernel)
theorem strange_wrong4 : ¬Law { fns with strange := fun W d n t f s => errorUnexpected_ { W with isStr := fun _ _ => true } d n t f s } := fun q => absurd ((strange_iff X _ _ _ _ _).1 ((q.strange X (some 16) none 13 (some ['f']) s0).1 _ rfl)) (by decide +kernel)
theorem impl_wrong1 : ¬Law { fns with impl := fun W a n _ m f l va s => vgetargskeywordsImpl_ W a n none m f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 (some 11) none ii ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong2 : ¬Law { fns with impl := fun W a n k _ f l va s => vgetargskeywordsImpl_ W a n k none f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1, 2] 1 none (some 13) ii ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong3 : ¬Law { fns with impl := fun W a _ k m f l va s => vgetargskeywordsImpl_ W a 0 k m f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1, 2] 2 none none ii ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong4 : ¬Law { fns with impl := fun W a n k m f l va s => vgetargskeywordsImpl_ W a n k m (f.takeWhile (· ≠ ':')) l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 none none ii ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong5 : ¬Law { fns with impl := fun W a n k m f l va s => vgetargskeywordsImpl_ W a n k m (f.filter (· ≠ '|')) l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 none none io ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong6 : ¬Law { fns with impl := fun W a n k m f l va s => vgetargskeywordsImpl_ W a n k m (f.filter (· ≠ '$')) l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1, 2] 2 none none (cs "i$i:f") ab va s0 (by decide))) (by decide +kernel)
theorem impl_wrong7 : ¬Law { fns with impl := fun W a n k m f l va s => (true, (vgetargskeywordsImpl_ W a n k m f l va s).2) } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 none none ii ab va s0 (by decide))) (by decide +kernel)
theorem keywords_wrong1 : ¬Law { fns with keywords := fun W a _ f l va s => vgetargskeywords_ W a none f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.keywords X 8 (some 11) ii ab va s0 (by decide))) (by decide +kernel)
theorem keywords_wrong2 : ¬Law { fns with keywords := fun W a k f l va s => vgetargskeywordsImpl_ W (W.items a s).reverse (W.items a s).length k none f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.keywords X 7 none ii ab va s0 (by decide))) (by decide +kernel)
theorem keywords_wrong3 : ¬Law { fns with keywords := fun W a k f l va s => vgetargskeywordsImpl_ W (W.items a s) (W.items a s).length none k f l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.keywords X 8 (some 11) ii ab va s0 (by decide))) (by decide +kernel)
theorem keywords_wrong4 : ¬Law { fns with keywords := fun W a k f l va s => vgetargskeywords_ W a k (f.takeWhile (· ≠ ':')) l va s } := fun q => absurd ((keywords_iff X _ _ _ _ _ _ _ _ _).1 (q.keywords X 8 none ii ab va s0 (by decide))) (by decide +kernel)
theorem parse_wrong1 : ¬Law { fns with parse := fun W a _ f l va s => parseTupleAndKeywords_ W a none f l va s } := fun q => absurd ((checked_iff X 1435 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parse X (some 8) (some 11) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parse_wrong2 : ¬Law { fns with parse := fun W a k f l va s => checked_ W 1436 a k f l va s } := fun q => absurd ((checked_iff X 1435 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parse X (some 10) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parse_wrong3 : ¬Law { fns with parse := fun W a k f l va s => vgetargskeywords_ W (a.getD W.none) k (f.getD []) (l.getD []) va s } := fun q => absurd ((checked_iff X 1435 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parse X (some 8) (some 7) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parse_wrong4 : ¬Law { fns with parse := fun W a k f l va s => parseTupleAndKeywords_ W a k (f.map (·.takeWhile (· ≠ ':'))) l va s } := fun q => absurd ((checked_iff X 1435 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parse X (some 8) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parseSizeT_wrong1 : ¬Law { fns with parseSizeT := fun W a _ f l va s => parseTupleAndKeywordsSizeT_ W a none f l va s } := fun q => absurd ((checked_iff X 1459 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parseSizeT X (some 8) (some 11) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parseSizeT_wrong2 : ¬Law { fns with parseSizeT := fun W a k f l va s => checked_ W 1460 a k f l va s } := fun q => absurd ((checked_iff X 1459 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parseSizeT X (some 10) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parseSizeT_wrong3 : ¬Law { fns with parseSizeT := fun W a k f l va s => vgetargskeywords_ W (a.getD W.none) k (f.getD []) (l.getD []) va s } := fun q => absurd ((checked_iff X 1459 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parseSizeT X (some 8) (some 7) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem parseSizeT_wrong4 : ¬Law { fns with parseSizeT := fun W a k f l va s => parseTupleAndKeywordsSizeT_ W a k (f.map (·.takeWhile (· ≠ ':'))) l va s } := fun q => absurd ((checked_iff X 1459 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.parseSizeT X (some 8) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem va_wrong1 : ¬Law { fns with va := fun W a _ f l va s => vaParseTupleAndKeywords_ W a none f l va s } := fun q => absurd ((checked_iff X 1485 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.va X (some 8) (some 11) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem va_wrong2 : ¬Law { fns with va := fun W a k f l va s => checked_ W 1486 a k f l va s } := fun q => absurd ((checked_iff X 1485 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.va X (some 10) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem va_wrong3 : ¬Law { fns with va := fun W a k f l va s => vgetargskeywords_ W (a.getD W.none) k (f.getD []) (l.getD []) va s } := fun q => absurd ((checked_iff X 1485 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.va X (some 8) (some 7) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem va_wrong4 : ¬Law { fns with va := fun W a k f l va s => vaParseTupleAndKeywords_ W a k (f.map (·.takeWhile (· ≠ ':'))) l va s } := fun q => absurd ((checked_iff X 1485 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.va X (some 8) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem vaSizeT_wrong1 : ¬Law { fns with vaSizeT := fun W a _ f l va s => vaParseTupleAndKeywordsSizeT_ W a none f l va s } := fun q => absurd ((checked_iff X 1510 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.vaSizeT X (some 8) (some 11) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem vaSizeT_wrong2 : ¬Law { fns with vaSizeT := fun W a k f l va s => checked_ W 1511 a k f l va s } := fun q => absurd ((checked_iff X 1510 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.vaSizeT X (some 10) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem vaSizeT_wrong3 : ¬Law { fns with vaSizeT := fun W a k f l va s => vgetargskeywords_ W (a.getD W.none) k (f.getD []) (l.getD []) va s } := fun q => absurd ((checked_iff X 1510 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.vaSizeT X (some 8) (some 7) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem vaSizeT_wrong4 : ¬Law { fns with vaSizeT := fun W a k f l va s => vaParseTupleAndKeywordsSizeT_ W a k (f.map (·.takeWhile (· ≠ ':'))) l va s } := fun q => absurd ((checked_iff X 1510 _ (by decide +kernel) _ _ _ _ _ _ _).1 (q.vaSizeT X (some 8) none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem array_wrong1 : ¬Law { fns with array := fun W a n _ f l va s => parseArrayAndKeywords_ W a n none f l va s } := fun q => absurd ((array_iff X _ _ _ _ _ _ _ _).1 (q.array X (some [1, 2]) 1 (some 13) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem array_wrong2 : ¬Law { fns with array := fun W a _ m f l va s => parseArrayAndKeywords_ W a 0 m f l va s } := fun q => absurd ((array_iff X _ _ _ _ _ _ _ _).1 (q.array X (some [1, 2]) 2 none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem array_wrong3 : ¬Law { fns with array := fun W a n m f l va s => vgetargskeywordsImpl_ W (a.getD []) n none m (f.getD []) (l.getD []) va s } := fun q => absurd ((array_iff X _ _ _ _ _ _ _ _).1 (q.array X (some [1, 2]) 1 (some 10) (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem array_wrong4 : ¬Law { fns with array := fun W a n m f l va s => parseArrayAndKeywords_ W (some (a.getD [])) n m f l va s } := fun q => absurd ((array_iff X _ _ _ _ _ _ _ _).1 (q.array X none 1 none (some ii) (some ab) va s0 (all_some (by decide)))) (by decide +kernel)
theorem f_parseFormat_wrong1 : ¬FastLaw { fast with parseFormat := fun f t _ s => parseFormat_ f t 0 s } := fun q => absurd ((format_only _ _ _ _ _ (q.parseFormat (cs "i$i") 2 2 s0 (by decide)))) (by decide +kernel)
theorem f_parseFormat_wrong2 : ¬FastLaw { fast with parseFormat := fun f t n s => parseFormat_ (f.takeWhile (· ≠ ':')) t n s } := fun q => absurd ((format_only _ _ _ _ _ (q.parseFormat ii 2 0 s0 (by decide)))) (by decide +kernel)
theorem f_parseFormat_wrong3 : ¬FastLaw { fast with parseFormat := fun f t n s => match parseFormat_ f t n s with | (some (a, b, _, d), s) => (some (a, b, 0, d), s) | r => r } := fun q => absurd ((format_only _ _ _ _ _ (q.parseFormat ii 2 0 s0 (by decide)))) (by decide +kernel)
theorem f_parseFormat_wrong4 : ¬FastLaw { fast with parseFormat := fun f t n s => parseFormat_ (f.takeWhile (· ≠ ':') ++ ':' :: f.takeWhile (· ≠ ':')) t n s } := fun q => absurd ((format_only _ _ _ _ _ (q.parseFormat (cs "iii") 2 0 s0 (by decide)))) (by decide +kernel)
theorem f_init1_wrong1 : ¬FastLaw { fast with init1 := fun W p s R => ((parserInit1_ W p s R).1, (parserInit1_ W p s R).2.1, R) } := fun q => absurd ((init1_iff X _ _ _ _).1 (q.init1 X 1 s0 (R0 io xb))) (by decide +kernel)
theorem f_init1_wrong2 : ¬FastLaw { fast with init1 := fun W p s R => parserInit1_ W p s (R.put p { R.get p with kwtuple := none }) } := fun q => absurd ((init1_iff X _ _ _ _).1 (q.init1 X 1 s0 Rn)) (by decide +kernel)
theorem f_init1_wrong3 : ¬FastLaw { fast with init1 := fun W p s R => ((parserInit1_ W p s R).1, (parserInit1_ W p s R).2.1, { (parserInit1_ W p s R).2.2 with head := R.head }) } := fun q => absurd ((init1_iff X _ _ _ _).1 (q.init1 X 1 s0 (R0 io xb))) (by decide +kernel)
theorem f_init1_wrong4 : ¬FastLaw { fast with init1 := fun W p s R => (true, (parserInit1_ W p s R).2) } := fun q => absurd ((init1_iff X _ _ _ _).1 (q.init1 X 1 s0 (R0 (cs "i") xb))) (by decide +kernel)
theorem f_init_wrong1 : ¬FastLaw { fast with init := fun W p s R => parserInit1_ W p s R } := fun q => absurd ((q.init X 1 s0 R1).1 (by decide +kernel)) (by decide +kernel)
theorem f_init_wrong2 : ¬FastLaw { fast with init := fun _ _ s R => (true, s, R) } := fun q => absurd ((init1_iff X _ _ _ _).1 ((q.init X 1 s0 (R0 io xb)).2 (by decide +kernel))) (by decide +kernel)
theorem f_init_wrong3 : ¬FastLaw { fast with init := fun W p s R => ((parserInit_ W p s R).1, (parserInit_ W p s R).2.1, (parserInit_ W p s R).2.2.put p { (parserInit_ W p s R).2.2.get p with once := true }) } := fun q => absurd ((init1_iff X _ _ _ _).1 ((q.init X 1 s0 (R0 (cs "i") xb)).2 (by decide +kernel))) (by decide +kernel)
theorem f_clear_wrong1 : ¬FastLaw { fast with clear := fun p R => R.put p { parserClear_ p R |>.get p with once := true } } := fun q => absurd ((q.clear 1 R1).2.1) (by decide +kernel)
theorem f_clear_wrong2 : ¬FastLaw { fast with clear := fun p R => R.put p { parserClear_ p R |>.get p with kwtuple := none } } := fun q => absurd ((q.clear 1 (parserInit_ X 1 s0 Rn).2.2).2.1) (by decide +kernel)
theorem f_clear_wrong3 : ¬FastLaw { fast with clear := fun p R => R.put p { parserClear_ p R |>.get p with fname := none } } := fun q => absurd ((q.clear 1 (parserInit_ X 1 s0 Rn).2.2).2.1) (by decide +kernel)
theorem f_clear_wrong4 : ¬FastLaw { fast with clear := fun p R => R.put p { parserClear_ p R |>.get p with format := none } } := fun q => absurd ((q.clear 1 R1).2.1) (by decide +kernel)
theorem f_fini_wrong1 : ¬FastLaw { fast with fini := fun R => { (match R.head with | some p => parserClear_ p (R.put p { R.get p with next := none }) | none => R) with head := none } } := fun q => absurd ((q.fini R2 [2, 1] (by decide +kernel)).2 1) (by decide +kernel)
theorem f_fini_wrong2 : ¬FastLaw { fast with fini := fun R => { fini_ R with head := R.head } } := fun q => absurd ((q.fini R2 [2, 1] (by decide +kernel)).1) (by decide +kernel)
theorem f_fini_wrong3 : ¬FastLaw { fast with fini := fun R => { R with head := none } } := fun q => absurd ((q.fini R2 [2, 1] (by decide +kernel)).2 1) (by decide +kernel)
theorem f_find_wrong1 : ¬FastLaw { fast with find := fun W n k key s => findIs_ W key (W.items n s) k } := fun q => absurd (((q.find X 13 [2] 17 s0).2 (by decide +kernel)).1 0 (by decide +kernel) (by decide +kernel) (fun j hj => absurd hj (Nat.not_lt_zero _))) (by decide +kernel)
theorem f_find_wrong2 : ¬FastLaw { fast with find := fun W n k key s => findEq_ W key s (W.items n s) k } := fun q => absurd (((q.find X 22 [1, 2] 4 s0).1 (by decide +kernel)).1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem f_find_wrong3 : ¬FastLaw { fast with find := fun _ _ k _ _ => k.head? } := fun q => absurd (((q.find X 13 [2] 3 s0).2 (by decide +kernel)).2 (by decide +kernel)) (by decide +kernel)
theorem f_impl_wrong8 : ¬FastLaw { fast with impl := fun W a n _ m p va s R => fastImpl_ W a n none m p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 (some 11) none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_impl_wrong9 : ¬FastLaw { fast with impl := fun W a n k _ p va s R => fastImpl_ W a n k none p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1, 2] 1 none (some 13) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_impl_wrong10 : ¬FastLaw { fast with impl := fun W a n k m p va s R => ((fastImpl_ W a n k m p va s R).1, (fastImpl_ W a n k m p va s R).2.1, R) } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 none none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_impl_wrong11 : ¬FastLaw { fast with impl := fun W a n k m p va s R => fastImpl_ W a n k m p va.reverse s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1, 2] 2 none none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_impl_wrong12 : ¬FastLaw { fast with impl := fun W a _ k m p va s R => fastImpl_ W a 0 k m p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.impl X [1] 1 none none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_vfast_wrong1 : ¬FastLaw { fast with fast := fun W a _ p va s R => fast_ W a none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.fast X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_vfast_wrong2 : ¬FastLaw { fast with fast := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length k none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.fast X (some 10) none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_vfast_wrong3 : ¬FastLaw { fast with fast := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length none k p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.fast X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tuple_wrong1 : ¬FastLaw { fast with tuple := fun W a _ p va s R => parseTupleAndKeywordsFast_ W a none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tuple X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tuple_wrong2 : ¬FastLaw { fast with tuple := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length k none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tuple X (some 10) none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tuple_wrong3 : ¬FastLaw { fast with tuple := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length none k p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tuple X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tupleSizeT_wrong1 : ¬FastLaw { fast with tupleSizeT := fun W a _ p va s R => parseTupleAndKeywordsFastSizeT_ W a none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tupleSizeT X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tupleSizeT_wrong2 : ¬FastLaw { fast with tupleSizeT := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length k none p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tupleSizeT X (some 10) none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_tupleSizeT_wrong3 : ¬FastLaw { fast with tupleSizeT := fun W a k p va s R => fastImpl_ W (W.items (a.getD W.none) s) (W.items (a.getD W.none) s).length none k p va s R } := fun q => absurd ((fastEntry_iff X _ _ _ _ _ _ _).1 (q.tupleSizeT X (some 8) (some 11) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stack_wrong1 : ¬FastLaw { fast with stack := fun W a n _ p va s R => parseStackAndKeywords_ W a n none p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stack X [1, 2] 1 (some 13) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stack_wrong2 : ¬FastLaw { fast with stack := fun W a _ m p va s R => parseStackAndKeywords_ W a 0 m p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stack X [1] 1 none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stack_wrong3 : ¬FastLaw { fast with stack := fun W a n m p va s R => fastImpl_ W a n m none p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stack X [1, 2] 1 (some 13) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stackSizeT_wrong1 : ¬FastLaw { fast with stackSizeT := fun W a n _ p va s R => parseStackAndKeywordsSizeT_ W a n none p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stackSizeT X [1, 2] 1 (some 13) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stackSizeT_wrong2 : ¬FastLaw { fast with stackSizeT := fun W a _ m p va s R => parseStackAndKeywordsSizeT_ W a 0 m p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stackSizeT X [1] 1 none (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_stackSizeT_wrong3 : ¬FastLaw { fast with stackSizeT := fun W a n m p va s R => fastImpl_ W a n m none p va s R } := fun q => absurd ((fastAt_iff X _ _ _ _ _ _ _ _ _).1 (q.stackSizeT X [1, 2] 1 (some 13) (some 1) va s0 (R0 io xb))) (by decide +kernel)
theorem f_unpack_wrong1 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n k m p mi ma 0 v b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1]) 1 none none (some 1) 1 1 1 false [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong2 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n k m p 0 ma mk v b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some []) 0 none none (some 1) 1 2 0 false [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong3 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n k m p mi ma mk false b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1, 2, 1]) 3 none none (some 1) 1 1 0 true [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong4 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n none m p mi ma mk v b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1]) 1 (some 11) none (some 1) 1 2 0 false [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong5 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n k none p mi ma mk v b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1, 2]) 1 none (some 13) (some 1) 1 2 0 false [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong6 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => (unpackKeywords_ W a n k m p mi ma mk v b s R |>.1, b, unpackKeywords_ W a n k m p mi ma mk v b s R |>.2.2) } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1, 2]) 1 none (some 13) (some 1) 1 2 0 false [] s0 (R0 io xb)))) (by decide +kernel)
theorem f_unpack_wrong7 : ¬FastLaw { fast with unpack := fun W a n k m p mi ma mk v b s R => unpackKeywords_ W a n k m p mi mi mk v b s R } := fun q => absurd (congrArg (fun r => (r.1, r.2.1, r.2.2.1)) ((unpackAt_iff X _ _ _ _ _ _ _ _ _ _ _ _ _).1 (q.unpack X (some [1, 2]) 2 none none (some 1) 1 2 0 false [] s0 (R0 io xb)))) (by decide +kernel)
end PyLean.CoreLibs.Gkw.Wrong
namespace PyLean.CoreLibs.Gkw
open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gkw.Wrong
open PyLean.CoreLibs.Gta.Real (Out R)
/-- PyArg_ParseArrayAndKeywords() with names in a tuple, and PyArg_ParseTupleAndKeywords() with the same arguments and the same keywords in a dict, leave the same exception. -/
def ArrayLikeTuple : Prop := ∀ {O S : Type} [DecidableEq O] (W : World O S) (args t d n : O) (format : T) (kwlist : List T) (va : List (VA O)) (s : St O S), W.isTuple t s = true → W.isDict d s = true → W.isTuple n s = true → Proper format → W.keys d s = W.items n s →
  W.items t s = (W.items args s).take (W.items t s).length → (∀ name s', W.getName d name s' = (.ok (fns.findStr W name s' (W.items n s') ((W.items args s').drop (W.items t s').length)), s')) →
  (fns.array W (some (W.items args s)) (W.items t s).length (some n) (some format) (some kwlist) va s).2.cur = (fns.parse W (some t) (some d) (some format) (some kwlist) va s).2.cur
/-- The world of the difftest, where the only dict that is looked into is {'b': 300, 'bad': 5} -/
abbrev Xd : World Nat Out := { X with getName := fun _ name s => (.ok (findStr_ X name s (X.items 14 s) ((X.items 25 s).drop (X.items 8 s).length)), s) }
def sd : R := { s0 with out := { tab := tab ++ [.tup none [1, 2, 1]] } }
theorem same (name : T) (s : R) : ∀ names k, findStr_ Xd name s names k = findStr_ X name s names k
  | [], _ => rfl
  | n :: names, k => by unfold findStr_; rw [same name s names]
/-- `f(5, b=300, bad=5)` for the format 'i|ii:f' and the names a, b and c -/
theorem arrayLikeTuple_refuted : ¬ArrayLikeTuple := fun h =>
  absurd (h Xd 25 8 12 14 (cs "i|ii:f") [['a'], ['b'], ['c']] [.adr 1, .adr 2, .adr 3] sd (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun name s => by show (Except.ok _, s) = (Except.ok (findStr_ Xd name s _ _), s); rw [same])) (by decide +kernel)
end PyLean.CoreLibs.Gkw
