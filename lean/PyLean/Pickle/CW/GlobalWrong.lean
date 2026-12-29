import PyLean.Pickle.CW.SaveGlobalLaw
import PyLean.Pickle.CW.SaveWrong

/-! Wrong functions that the laws of `save_reduce`, `save_global` and their helpers refuse. -/

namespace PyLean.Pickle.CW
open PyLean

/-! ### `save_reduce` -/
/-- 0 is None. 1 to 9 can be called, 1 is `__newobj__`, 2 `__newobj_ex__`; 10 to 19 are classes, 20 to 29 tuples, 30 a dict, 40 to 49 iterators. The tuple 20 is empty, 21 is (10, 5), 22 is (10, 20, 30), 23 is (11, 5). The object 7 is in the memo. The repr of 11 raises. -/
def PR : RParts S where
  save x := if x = 99 then fail (.user 1) else lg x
  memoPut o := lg (1000 + o)
  memoGet o := lg (2000 + o)
  seen _ o := decide (o = 7)
  batchList x o := lg (3000 + 10 * x + o)
  batchDict x o := lg (4000 + 10 * x + o)
  note e t := match e with | .user n => .py (.named (toString n) t) | e => e
  fullName n := toString n
  repr n := lgP (6000 + n) (if n = 11 then .error (.user 9) else .ok (toString n))
  noneObj := 0
  callable x := decide (1 ≤ x ∧ x < 20)
  isTuple x := decide (20 ≤ x ∧ x < 30)
  isClass x := decide (10 ≤ x ∧ x < 20)
  isDict x := decide (x = 30)
  isIter x := decide (40 ≤ x ∧ x < 50)
  items x := if x = 21 then [10, 5] else if x = 22 then [10, 20, 30] else if x = 23 then [11, 5] else []
  name c := lgP 60 (.ok (some (some (if c = 1 then "__newobj__" else if c = 2 then "__newobj_ex__" else "f"))))
  classOf _ := lgP 61 (.ok 10)
  newOf _ := lgP 62 (.ok 63)
  partialOf l k := lgP (l.foldl (fun a b => 100 * a + b) k) (.ok 64)
  tuple l s := (l.length + 65, (s.1, s.2 ++ [66]))
/-- No note -/
def wRe1' : SaveReduce := fun P => saveReduce { P with note := fun e _ => e }
/-- The object is not looked for in the memo. -/
def wRd1' : SaveReduce := fun P => saveReduce { P with seen := fun _ _ => false }
/-- A state setter is dropped. -/
def wRd2' : SaveReduce := fun P l => saveReduce P (l.take 5)
/-- Any class is right for `__newobj__`. -/
def wRd3' : SaveReduce := fun P => saveReduce { P with classOf := fun o p s => let r := P.classOf o p s; (.ok 11, r.2) }
/-- Seven items are allowed. -/
def wRd4' : SaveReduce := fun P l => saveReduce P (l.take 6)
/-- NEWOBJ_EX from protocol 2 on -/
def wRd5' : SaveReduce := fun P l o w s => if w.proto = 3 then lift (fun _ => 4) (saveReduce P l o) w s else saveReduce P l o w s
/-- A repr that raises is replaced by a text. -/
def wRd6' : SaveReduce := fun P => saveReduce { P with repr := safeRepr P.repr }
/-- The first two words of the notes are missing. -/
def wRd7' : SaveReduce := fun P => saveReduce { P with note := fun e t => P.note e (String.ofList (t.toList.drop 17)) }
theorem given (l : List Nat) (i : Nat) : Given PR l i ((l[i]?).filter (· ≠ 0)) := by
  intro v; rw [Option.filter_eq_some_iff]; simp [PR]
theorem tail_ok (o st li di se) : Tail PR o st li di se (finishReduce PR o st li di se) := by
  intro w s
  refine ⟨fun h => by simp only [finishReduce, h, if_true], fun h ns nf h1 h2 => ?_⟩
  have key : ∀ t, Tail PR o st li di se t → t = finishReduce PR o st li di se := fun t ht => tail_eq ht
  let t : Step S := fun w s => if PR.seen w o then seq [put [0x30], PR.memoGet o] w s else seq ([PR.memoPut o] ++ (li.toList.map (PR.batchList · o)) ++ (di.toList.map (PR.batchDict · o)) ++
    (if st = none then [] else if se = none then [ns, put [0x62]] else [nf, PR.save o, ns, put [0x86, 0x52, 0x30]])) w s
  have : Tail PR o st li di se t := by
    intro w s
    refine ⟨fun h => by simp only [t, h, if_true], fun h ns' nf' h1' h2' => ?_⟩
    have a : st ≠ none → ns' = ns := by cases st with | none => simp | some x => intro _; rw [noted_eq (h1 x rfl), noted_eq (h1' x rfl)]
    have b : se ≠ none → nf' = nf := by cases se with | none => simp | some x => intro _; rw [noted_eq (h2 x rfl), noted_eq (h2' x rfl)]
    simp only [t, h, Bool.false_eq_true, if_false]
    by_cases c : st = none
    · simp only [c, if_true]
    · by_cases d : se = none
      · simp only [d, if_true, a c]
      · simp only [d, if_false, a c, b d]
  have e := congrFun (congrFun (key t this) w) s
  rw [← e]; simp only [t, h, Bool.false_eq_true, if_false]
/-- The law on a tuple of five or six whose checks pass -/
def rdUse {f : SaveReduce} (h : SaveReduceLaw @f) (l : List Nat) (o p : Nat) (c a r) (hl : l = c :: a :: r) (hr : r.length ≤ 4) (h1 : PR.callable c = true) (h2 : PR.isTuple a = true)
    (h3 : ∀ x, (l[3]?).filter (· ≠ 0) = some x → PR.isIter x = true) (h4 : ∀ x, (l[4]?).filter (· ≠ 0) = some x → PR.isIter x = true) (h5 : ∀ x, (l[5]?).filter (· ≠ 0) = some x → PR.callable x = true) :=
  (((((h S PR l o (w1 p 1 0) s0).2 c a r hl hr _ _ _ _ (given l 2) (given l 3) (given l 4) (given l 5)).2.2 h1 h2).2 h3).2 h4).2 h5 _ (tail_ok o _ _ _ _)
theorem wRe1'_no : ¬SaveReduceLaw @wRe1' := fun h => absurd (congrArg ob ((rdUse h [99 - 96, 20, 99] 1 0 3 20 [99] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).1 (by decide) _ _ (noted_ok _ _ _ _) (noted_ok _ _ _ _))) (by decide +kernel)
theorem wRd1'_no : ¬SaveReduceLaw @wRd1' := fun h => absurd (congrArg ob ((rdUse h [3, 20] 7 0 3 20 [] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).1 (by decide) _ _ (noted_ok _ _ _ _) (noted_ok _ _ _ _))) (by decide +kernel)
theorem wRd2'_no : ¬SaveReduceLaw @wRd2' := fun h => absurd (congrArg ob ((rdUse h [3, 20, 8, 0, 0, 4] 1 0 3 20 [8, 0, 0, 4] rfl (by decide) rfl rfl (by simp) (by simp) (by simp [PR])).1 (by decide) _ _ (noted_ok _ _ _ _) (noted_ok _ _ _ _))) (by decide +kernel)
theorem wRd3'_no : ¬SaveReduceLaw @wRd3' := fun h => absurd (congrArg ob (((((rdUse h [1, 23] 1 2 1 23 [] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).2 (by decide)).2 _ _ _ rfl).2.1 rfl).2 11 [5] rfl |>.2 rfl |>.2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl |>.1 _ _ _ rfl)) (by decide +kernel)
theorem wRd4'_no : ¬SaveReduceLaw @wRd4' := fun h => absurd (congrArg ob ((h S PR [3, 20, 0, 0, 0, 0, 0] 1 (w1 0 1 0) s0).1 (by decide))) (by decide +kernel)
theorem wRd5'_no : ¬SaveReduceLaw @wRd5' := fun h => absurd (congrArg ob (((((((rdUse h [2, 22] 1 3 2 22 [] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).2 (by decide)).2 _ _ _ rfl).1 rfl).2 10 20 30 rfl).2.2.2 rfl rfl rfl).2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl _ _ rfl _ (noted_ok _ _ _ _))) (by decide +kernel)
theorem wRd6'_no : ¬SaveReduceLaw @wRd6' := fun h => by
  have a := ((((rdUse h [1, 23] 1 2 1 23 [] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).2 (by decide)).2 _ _ _ rfl).2.1 rfl).2 11 [5] rfl
  have b := ((a.2 rfl).2 10 _ _ rfl).1 (by decide)
  exact absurd (congrArg ob ((b.2 _ _ _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wRd7'_no : ¬SaveReduceLaw @wRd7' := fun h => absurd (congrArg ob ((rdUse h [3, 20, 99] 1 0 3 20 [99] rfl (by decide) rfl rfl (by simp) (by simp) (by simp)).1 (by decide) _ _ (noted_ok _ _ _ _) (noted_ok _ _ _ _))) (by decide +kernel)

/-! ### Dotted names -/
/-- An empty part is dropped. -/
def wSp1 : Txt → List Txt := fun t => (splitPath t).filter (· ≠ [])
/-- Only the first dot counts. -/
def wSp2 : Txt → List Txt := fun t => match splitPath t with | a :: b :: l => [a, joinPath (b :: l)] | l => l
def wSp3 : Txt → List Txt := fun t => (splitPath t).reverse
theorem wSp1_no : ¬SplitLaw wSp1 := fun h => absurd (h [0x2e]).1 (by decide +kernel)
theorem wSp2_no : ¬SplitLaw wSp2 := fun h => absurd ((h [1, 0x2e, 2, 0x2e, 3]).2.1 [2, 0x2e, 3] (by decide +kernel)) (by decide)
theorem wSp3_no : ¬SplitLaw wSp3 := fun h => absurd (h [1, 0x2e, 2]).2.2 (by decide +kernel)
def wJn1 : List Txt → Txt := List.flatten
def wJn2 : List Txt → Txt := fun l => l.flatMap (· ++ [0x2e])
def wJn3 : List Txt → Txt := fun l => joinPath l.tail
theorem wJn1_no : ¬JoinLaw wJn1 := fun h => absurd (h [[1], [2]]) (by decide +kernel)
theorem wJn2_no : ¬JoinLaw wJn2 := fun h => absurd (h [[1], [2]]) (by decide +kernel)
theorem wJn3_no : ¬JoinLaw wJn3 := fun h => absurd (h [[1], [2]]) (by decide +kernel)
/-- The underscores of the class stay. -/
def wMg1 : List Txt → Bool × List Txt := fun l => match l with | [a, b] => if (manglePath l).1 then (true, [a, 0x5f :: a ++ b]) else (false, l) | _ => manglePath l
/-- `__x__` is mangled too. -/
def wMg2 : List Txt → Bool × List Txt := fun l => match l with | [a, b] => if b.take 2 = [0x5f, 0x5f] then (true, [a, 0x5f :: a ++ b]) else (false, l) | _ => manglePath l
/-- The answer is always 0. -/
def wMg3 : List Txt → Bool × List Txt := fun l => (false, (manglePath l).2)
theorem wMg1_no : ¬MangleLaw wMg1 := fun h => by
  obtain ⟨c, h1, h2⟩ := (h [[0x5f, 0x41], [0x5f, 0x5f, 0x78]]).1.2.2 0 _ _ rfl rfl
  have := ((h2.2 (by unfold Private; decide) [0x5f] [0x41] rfl (by decide) (by decide)).2 (by decide))
  subst this; exact absurd h1 (by decide +kernel)
theorem wMg2_no : ¬MangleLaw wMg2 := fun h => by
  obtain ⟨c, h1, h2⟩ := (h [[0x41], [0x5f, 0x5f, 0x78, 0x5f, 0x5f]]).1.2.2 0 _ _ rfl rfl
  have := h2.1 (by unfold Private; decide)
  subst this; exact absurd h1 (by decide +kernel)
theorem wMg3_no : ¬MangleLaw wMg3 := fun h => absurd ((h [[0x41], [0x5f, 0x5f, 0x78]]).2.2 (by decide +kernel)) (by decide)

/-! ### Modules -/
/-- The object 1 has the name [1]; `sys.modules` is 50, with the module 51 as 60 and 52 as `__main__`. `f` changes what the tests need. -/
def PG : GParts S where
  save x := lg x
  memoPut o := lg (1000 + o)
  text x := if x = 61 then some (txt "__main__") else if x = 70 then some [1] else if x = 71 then some [1, 0x2e, 2] else if x = 72 then some [200] else if x = 73 then none else some [2]
  typeName _ := "T"
  fullName _ := String.ofList (List.replicate 201 'x')
  str t := fun s => (80 + t.length, (s.1, s.2 ++ [500 + t.length]))
  repr n := lgP 67 (if n = 99 then .error (.user 9) else .ok (toString n))
  show' n := lgP 68 (.ok (toString n))
  showExc _ := lgP 69 (.ok "E")
  opt x t := lgP (100 + x) (if x = 53 then .error (.user 3) else .ok (if t = txt "__module__" then (if x = 1 then some 62 else none) else if x = 51 ∨ x = 52 then some 1 else none))
  attr x _ := lgP (200 + x) (if x = 1 then .ok 70 else if x = 90 then .ok 1 else .error (.user 5))
  isAttrErr e := decide (e = .user 5)
  isImportErr e := decide (e = .user 6)
  noneObj := 0
  sysModules := lgP 50 (.ok 50)
  isDict _ := true
  entries _ _ := [some (61, 52), some (60, 51)]
  iter _ := lgP 55 (.ok 56)
  next _ := lgP 57 (.ok none)
  getItem _ _ := lgP 58 (.ok 51)
  imp m := lgP 59 (if m = 62 then .ok 90 else .error (.user 6))
  which _ _ _ := lgP 62 (.ok 62)
  ext _ _ := lgP 63 (.ok none)
  names _ _ := lgP 64 (.ok (some 65))
  imports _ := lgP 66 (.ok (some 67))
  pair _ := some (68, 69)
  fixImports a b := lgP (6400 + a + b) (.ok (68, 69))
  getattrObj := 77
def noP : Pub := (w1 2 1 0).pub
def obo {α : Type} (z : Out S α) : Except Exc α × S := (z.1, z.2.2)
def wCp1 : CheckPath := fun _ _ _ => .pure ()
def wCp2 : CheckPath := fun P o path => if path.head? = some (txt "<locals>") then checkPath P o path else .pure ()
def wCp3 : CheckPath := fun P _ path => checkPath P 0 path
/-- A repr that raises is replaced by a text. -/
def wCp4 : CheckPath := fun P => checkPath { P with repr := safeRepr P.repr }
theorem wCp1_no : ¬CheckPathLaw @wCp1 := fun h => absurd (congrArg obo (((h S PG 1 [txt "<locals>"] noP s0).1 (by decide)).2 _ _ _ rfl)) (by decide +kernel)
theorem wCp4_no : ¬CheckPathLaw @wCp4 := fun h => absurd (congrArg obo (((h S PG 99 [txt "<locals>"] noP s0).1 (by decide)).1 _ _ _ rfl)) (by decide +kernel)
/-- `tp_name` in place of the whole name -/
def wDp1 : DottedPath := fun P => dottedPath { P with fullName := P.typeName }
/-- The name is cut after 200 bytes. -/
def wDp2 : DottedPath := fun P => dottedPath { P with fullName := fun n => cut 200 (P.fullName n) }
/-- Another object than a str has no parts. -/
def wDp3 : DottedPath := fun P n => match dottedPath P n with | .error _ => .ok [] | r => r
/-- One split at most -/
def wDp4 : DottedPath := fun P n => (dottedPath P n).map fun l => match l with | a :: b :: c => [a, joinPath (b :: c)] | l => l
theorem wDp1_no : ¬DottedPathLaw @wDp1 := fun h => absurd ((h S PG 73).1 (by decide +kernel)) (by decide +kernel)
theorem wDp2_no : ¬DottedPathLaw @wDp2 := fun h => absurd ((h S PG 73).1 (by decide +kernel)) (by decide +kernel)
theorem wDp3_no : ¬DottedPathLaw @wDp3 := fun h => absurd ((h S PG 73).1 (by decide +kernel)) (by decide +kernel)
theorem wDp4_no : ¬DottedPathLaw @wDp4 := fun h => by
  obtain ⟨l, e, -, k, -⟩ := (h S { PG with text := fun _ => some [0x2e, 0x2e] } 1).2 _ rfl
  have : l = [[], [0x2e]] := Except.ok.inj (e.symm.trans (by decide +kernel))
  subst this; exact absurd (k [0x2e] (by simp)) (by decide)
theorem wCp2_no : ¬CheckPathLaw @wCp2 := fun h => absurd (congrArg obo (((h S PG 1 [[1], txt "<locals>"] noP s0).1 (by decide)).2 _ _ _ rfl)) (by decide +kernel)
theorem wCp3_no : ¬CheckPathLaw @wCp3 := fun h => absurd (congrArg obo (((h S PG 1 [txt "<locals>"] noP s0).1 (by decide)).2 _ _ _ rfl)) (by decide +kernel)
/-- Only the last name is looked up. -/
def wGp1 : GetPath := fun P o l => getPath P o (l.drop (l.length - 1))
/-- An exception is dropped and the last object is the answer. -/
def wGp2 : GetPath := fun P o l p s => match getPath P o l p s with | (.error _, r) => (.ok o, r) | r => r
/-- With `raises` as without -/
def wGp3 : GetPathOpt := fun P o l => (getPath P o l).bind fun x => Q.pure (some x)
/-- After a missing name the others are looked up in the same object. -/
def wGp4 : GetPathOpt := fun P o l => match l with | [a, b] => (P.opt o a).bind fun x => P.opt (x.getD o) b | l => getPathOpt P o l
def obq {α : Type} (q : Q S α) : Except Exc α × S := let r := q noP s0; (r.1, r.2.2)
theorem wGp1_no : ¬GetPathLaw @wGp1 @getPathOpt := fun h => absurd (congrArg obq (((h S PG).1 90).2 [[1]] [2])) (by decide +kernel)
theorem wGp2_no : ¬GetPathLaw @wGp2 @getPathOpt := fun h => absurd (congrArg obq (((h S PG).1 50).2 [] [2])) (by decide +kernel)
theorem wGp3_no : ¬GetPathLaw @getPath @wGp3 := fun h => absurd (congrArg obq (((h S PG).2 50).2 [] [2])) (by decide +kernel)
theorem wGp4_no : ¬GetPathLaw @getPath @wGp4 := fun h => absurd (congrArg obq (((h S PG).2 50).2 [[1]] [2])) (by decide +kernel)
/-- `__main__` is searched too. -/
def wCm1 : CheckMod := fun P n m o l => checkModule { P with text := fun _ => none } n m o l
/-- Any object with the name is right. -/
def wCm2 : CheckMod := fun P n m o l => if m = P.noneObj ∨ P.text n = some (txt "__main__") ∨ P.text n = some (txt "__mp_main__") then checkModule P n m o l else (getPathOpt P m l).bind fun c => Q.pure c.isSome
/-- An exception is dropped. -/
def wCm3 : CheckMod := fun P n m o l p s => match checkModule P n m o l p s with | (.error _, r) => (.ok false, r) | r => r
theorem wCm1_no : ¬CheckModuleLaw @wCm1 := fun h => absurd (congrArg obq ((h S PG 61 52 1 [[1]]).1 (.inr (.inl rfl)))) (by decide +kernel)
theorem wCm2_no : ¬CheckModuleLaw @wCm2 := fun h => absurd (congrArg (·.1) (((h S PG 60 51 2 [[1]]).2 (by decide) (by decide +kernel) (by decide +kernel) _ (getPath_law S PG).2 noP s0).2 _ _ _ rfl)) (by decide +kernel)
theorem wCm3_no : ¬CheckModuleLaw @wCm3 := fun h => absurd (congrArg (·.1) (((h S PG 60 53 2 [[1]]).2 (by decide) (by decide +kernel) (by decide +kernel) _ (getPath_law S PG).2 noP s0).1 _ _ _ rfl)) (by decide +kernel)
/-- `__module__` is taken without a look. -/
def wWh1 : WhichF := fun P m o n l => (P.opt o (txt "__module__")).bind fun r => match r with | some x => Q.pure x | none => whichModule P m o n l
/-- An ImportError goes on as it is. -/
def wWh2 : WhichF := fun P => whichModule { P with isImportErr := fun _ => false }
/-- The module that the search finds is imported too. -/
def wWh3 : WhichF := fun P m o n l => (whichModule P m o n l).bind fun x => (P.imp x).bind fun _ => Q.pure x
/-- `<locals>` is not looked for. -/
def wWh4 : WhichF := fun P m o n l => whichModule P m o n (l.filter (· ≠ txt "<locals>"))
/-- A repr that raises is replaced by a text. -/
def wWh5 : WhichF := fun P => whichModule { P with repr := safeRepr P.repr }
theorem wWh1_no : ¬WhichLaw @wWh1 := fun h => absurd (congrArg obo (((((h S PG 9 1 70 [[1]] noP s0).2 (by decide)).2 (some 62) _ _ rfl).1 62 rfl (by decide)).2 90 _ _ rfl _ (getPath_law S PG).1 |>.2 1 _ _ rfl |>.1 rfl)) (by decide +kernel)
theorem wWh2_no : ¬WhichLaw @wWh2 := fun h => absurd (congrArg obo ((((h S { PG with opt := fun _ _ => lgP 100 (.ok (some 60)) } 9 1 70 [[1]] noP s0).2 (by decide)).2 (some 60) _ _ rfl).1 60 rfl (by decide) |>.1 (.user 6) _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wWh3_no : ¬WhichLaw @wWh3 := fun h => by
  have a := ((((((h S { PG with opt := fun x t => if x = 1 then lgP 100 (.ok none) else PG.opt x t } 9 1 70 [[1]] noP s0).2 (by decide)).2 none _ _ rfl).2 (.inl rfl)).2 50 _ _ rfl).1 rfl) (fun x => checkModule _ x.1 x.2 1 [[1]]) (fun x => checkModule_law S _ x.1 x.2 1 [[1]]) 1 1 _ _
    (.step .start rfl rfl) (by decide)
  exact absurd (congrArg obo (((a.2 _ _ _ rfl).2 (60, 51) 2 rfl).2 true _ _ rfl rfl)) (by decide +kernel)
theorem wWh4_no : ¬WhichLaw @wWh4 := fun h => absurd (congrArg obo (((h S PG 9 1 70 [txt "<locals>"] noP s0).1 (by decide)).2 _ _ _ rfl)) (by decide +kernel)
theorem wWh5_no : ¬WhichLaw @wWh5 := fun h => absurd (congrArg obo (((h S PG 9 99 70 [txt "<locals>"] noP s0).1 (by decide)).1 _ _ _ rfl)) (by decide +kernel)
/-- Only modules are renamed. -/
def wFx1 : FixF := fun P => fixImports { P with names := fun _ _ => Q.pure none }
/-- The name goes with the module name of Python 3. -/
def wFx2 : FixF := fun P m n => (fixImports P m n).bind fun r => Q.pure (m, r.2)
/-- Values are not checked. -/
def wFx3 : FixF := fun P => fixImports { P with text := fun _ => some [] }
theorem wFx1_no : ¬FixImportsLaw @wFx1 := fun h => absurd (congrArg obo ((((h S PG 1 2 noP s0).2 (some 65) _ _ rfl).1 65 rfl).2 68 69 rfl |>.2 (by decide) (by decide))) (by decide +kernel)
theorem wFx2_no : ¬FixImportsLaw @wFx2 := fun h => absurd (congrArg obo ((((h S PG 1 2 noP s0).2 (some 65) _ _ rfl).1 65 rfl).2 68 69 rfl |>.2 (by decide) (by decide))) (by decide +kernel)
theorem wFx3_no : ¬FixImportsLaw @wFx3 := fun h => absurd (congrArg obo ((((h S { PG with pair := fun _ => some (73, 69) } 1 2 noP s0).2 (some 65) _ _ rfl).1 65 rfl).2 73 69 rfl |>.1 (.inl rfl))) (by decide +kernel)

/-! ### `save_global` -/
/-- The registry is not asked. -/
def wGl1 : SaveGlobal := fun P => saveGlobal { P with ext := fun _ _ => Q.pure none }
/-- STACK_GLOBAL from protocol 3 on -/
def wGl2 : SaveGlobal := fun P o n => lift (fun p => if p = 3 then 4 else p) (saveGlobal P o n)
/-- The object does not go to the memo. -/
def wGl3 : SaveGlobal := fun P => saveGlobal { P with memoPut := fun _ => drp }
/-- A name that is given is not used. -/
def wGl4 : SaveGlobal := fun P o _ => saveGlobal P o none
/-- A code of 256 goes in one byte. -/
def wGl5 : SaveGlobal := fun P => saveGlobal { P with ext := fun m n p s => match P.ext m n p s with | (.ok (some (.ok c)), r) => (.ok (some (.ok (c % 256))), r) | r => r }
/-- The name of a type is cut after 200 bytes. -/
def wGl6 : SaveGlobal := fun P => saveGlobal { P with fullName := fun n => cut 200 (P.fullName n) }
/-- A repr that raises is replaced by a text. -/
def wGl7 : SaveGlobal := fun P => saveGlobal { P with repr := safeRepr P.repr }
theorem wGl6_no : ¬SaveGlobalLaw @wGl6 := fun h => absurd (congrArg ob (((h S PG 1 (some 73) (w1 4 1 0) s0).1 73 rfl).1 (by decide +kernel))) (by decide +kernel)
def glUse {f : SaveGlobal} (h : SaveGlobalLaw @f) (P : GParts S) (n p : Nat) (hn : P.text n = some [1]) (m p1 s1) (hw : P.which 1 n [[1]] (w1 p 1 0).pub s0 = (.ok m, p1, s1)) :=
  (((h S P 1 (some n) (w1 p 1 0) s0).1 n rfl).2 _ hn _ _ (split_law [1]) (mangle_law [[1]]).1 n s0 (fun _ => rfl) (fun a => absurd rfl a)).2 m p1 s1 hw
theorem wGl7_no : ¬SaveGlobalLaw @wGl7 := fun h =>
  let P := { PG with repr := fun n => lgP 67 (if n = 62 then .error (.user 9) else .ok (toString n)), text := fun x => if x = 70 then some [1] else some [200] }
  absurd (congrArg ob ((((glUse h P 70 2 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.1 rfl).2 (by decide) (linesOf P 62 70) (fun w s => ⟨fun _ => lines_ok _ _ _ _ _, fun a b l e => absurd ((show (manglePath [[1]]).2.length = 1 by decide +kernel).symm.trans (congrArg List.length e)) (by simp)⟩) (fun t v s => let x := P.str t s; seq [P.save x.1, put [0x86], put [0x52]] v x.2) (fun t v s x s1 e => by dsimp only; rw [e]; rfl))) (by decide +kernel)
theorem wGl1_no : ¬SaveGlobalLaw @wGl1 := fun h => absurd (congrArg ob (((glUse h { PG with ext := fun _ _ => lgP 63 (.ok (some (.ok 5))) } 70 4 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.2 _ rfl |>.2 5 rfl |>.2 5 rfl (by decide) (by decide) |>.1 (by decide))) (by decide +kernel)
theorem wGl2_no : ¬SaveGlobalLaw @wGl2 := fun h => absurd (congrArg ob ((((glUse h PG 70 3 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.1 rfl).2 (by decide) (linesOf PG 62 70) (fun w s => ⟨fun _ => lines_ok _ _ _ _ _, fun a b l e => absurd ((show (manglePath [[1]]).2.length = 1 by decide +kernel).symm.trans (congrArg List.length e)) (by simp)⟩) (fun t v s => let x := PG.str t s; seq [PG.save x.1, put [0x86], put [0x52]] v x.2) (fun t v s x s1 e => by dsimp only; rw [e]; rfl))) (by decide +kernel)
theorem wGl3_no : ¬SaveGlobalLaw @wGl3 := fun h => absurd (congrArg ob ((((glUse h PG 70 4 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.1 rfl).1 (by decide))) (by decide +kernel)
theorem wGl4_no : ¬SaveGlobalLaw @wGl4 := fun h => absurd (congrArg ob ((((glUse h PG 70 4 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.1 rfl).1 (by decide))) (by decide +kernel)
theorem wGl5_no : ¬SaveGlobalLaw @wGl5 := fun h => absurd (congrArg ob (((glUse h { PG with ext := fun _ _ => lgP 63 (.ok (some (.ok 257))) } 70 4 rfl _ _ _ rfl).2 (by decide)).2 _ _ _ rfl |>.2 _ rfl |>.2 257 rfl |>.2 257 rfl (by decide) (by decide) |>.2.1 (by decide) (by decide))) (by decide +kernel)
end PyLean.Pickle.CW
