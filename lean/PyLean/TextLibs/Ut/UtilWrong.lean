import PyLean.TextLibs.Ut.AssertsWrong
import PyLean.TextLibs.Ut.UtilLists

/-! The laws of Lib/unittest/util.py, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- n times the character c -/
def times (n : Nat) (c : Nat := 97) : T := List.replicate n c
/-! ### _shorten -/
def ShortenL : (T × Int × Int → M V) → Prop := Obeys fun a => ShortenAt a.1 a.2.1 a.2.2
theorem shorten_law : ShortenL fun a => shortenU a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => shortenU_iff
theorem shorten_wrong {p} (t a b) (d : look [] (p (t, a, b) w0 ab) ≠ look [] (shortenU t a b w0 ab)) : ¬ShortenL p := not_obeys (f := fun a : T × Int × Int => shortenU a.1 a.2.1 a.2.2) (fun _ _ _ _ => shortenU_iff) [] _ w0 ab d
/-- `>=` -/
theorem shorten_wrong1 : ¬ShortenL (fun a => if (a.1.length : Int) - a.2.1 - a.2.2 = 12 then return .str (cs "[12 chars]") else shortenU a.1 a.2.1 a.2.2) := shorten_wrong (times 12) 0 0 (by decide +kernel)
/-- The number of all characters -/
theorem shorten_wrong2 : ¬ShortenL (fun a => do let t ← shorten a.1 a.2.1 a.2.2; if t = a.1 then return .str t else return .str (a.1.take a.2.1.toNat ++ (cs "[" ++ (Bd.num a.1.length ++ (cs " chars]" ++ a.1.drop (a.1.length - a.2.2.toNat)))))) := shorten_wrong (times 20) 1 1 (by decide +kernel)
/-- `s[-suffixlen:]`, which is all of s for 0 -/
theorem shorten_wrong3 : ¬ShortenL (fun a => if a.2.2 = 0 then return .str (a.1.take a.2.1.toNat ++ (cs "[" ++ (Bd.num (a.1.length - a.2.1) ++ (cs " chars]" ++ a.1)))) else shortenU a.1 a.2.1 a.2.2) := shorten_wrong (times 20) 1 0 (by decide +kernel)
/-- A negative length is 0. -/
theorem shorten_wrong4 : ¬ShortenL (fun a => shortenU a.1 (max a.2.1 0) a.2.2) := shorten_wrong (times 20) (-1) 3 (by decide +kernel)

/-! ### _common_prefix -/
def CommonPrefixL : (List T → M V) → Prop := Obeys CommonPrefixAt
theorem commonPrefix_law : CommonPrefixL commonPrefixU := obeys fun _ _ _ _ => commonPrefixU_iff
theorem commonPrefix_wrong {p} (l) (d : look [] (p l w0 ab) ≠ look [] (commonPrefixU l w0 ab)) : ¬CommonPrefixL p := not_obeys (At := CommonPrefixAt) (fun _ _ _ _ => commonPrefixU_iff) [] l w0 ab d
/-- The first and the last text only -/
theorem commonPrefix_wrong1 : ¬CommonPrefixL (fun l => commonPrefixU [l.headD [], l.getLastD []]) := commonPrefix_wrong [cs "ab", cs "x", cs "ab"] (by decide +kernel)
/-- The least text itself -/
theorem commonPrefix_wrong2 : ¬CommonPrefixL (fun l => return .str (minT (l.headD []) l)) := commonPrefix_wrong [cs "ab", cs "ac"] (by decide +kernel)
/-- One character less -/
theorem commonPrefix_wrong3 : ¬CommonPrefixL (fun l => do match ← commonPrefixU l with | .str t => return .str (t.take 1) | v => return v) := commonPrefix_wrong [cs "abc", cs "abd"] (by decide +kernel)
/-- min() of nothing raises. -/
theorem commonPrefix_wrong4 : ¬CommonPrefixL (fun l => if l = [] then raise (valueX (cs "min() iterable argument is empty")) else commonPrefixU l) := commonPrefix_wrong [] (by decide +kernel)

/-! ### safe_repr -/
def SafeReprL : (V × Option V → M V) → Prop := Obeys fun a w s y => ∀ v, Arg a.2 (.bool false) v → SafeReprAt a.1 v w s y
theorem safeReprA_iff (a : V × Option V) (w s y) : (∀ v, Arg a.2 (.bool false) v → SafeReprAt a.1 v w s y) ↔ y = safeReprA a.1 a.2 w s := given (f := fun v => safeReprU a.1 v w s) fun _ => safeReprU_iff
theorem safeRepr_law : SafeReprL fun a => safeReprA a.1 a.2 := obeys safeReprA_iff
theorem safeRepr_wrong {p} (v o w) (d : look [] (p (v, o) w ab) ≠ look [] (safeReprA v o w ab)) : ¬SafeReprL p := not_obeys (f := fun a : V × Option V => safeReprA a.1 a.2) safeReprA_iff [] (v, o) w ab d
def says (n : Nat) : World := by_ [("repr", .ok (.str (times n)))]
/-- short is true when it is left out. -/
theorem safeRepr_wrong1 : ¬SafeReprL (fun a => safeReprU a.1 (dflt a.2 (.bool true))) := safeRepr_wrong (.obj 1) none (says 81) (by decide +kernel)
/-- A repr that raises is the caller's. -/
theorem safeRepr_wrong2 : ¬SafeReprL (fun a => do let t ← reprM a.1; return .str t) := safeRepr_wrong (.obj 1) none (by_ [("repr", .error RT)]) (by decide +kernel)
/-- `except:` -/
theorem safeRepr_wrong3 : ¬SafeReprL (fun a => do match ← tryE (reprM a.1) ["BaseException"] with | .inl _ => call "object.__repr__" [a.1] | .inr t => return .str t) := safeRepr_wrong (.obj 1) none (by_ [("repr", .error KI), ("object.__repr__", .ok (st "x"))]) (by decide +kernel)
/-- `<=`: 80 characters are cut to 80 too. -/
theorem safeRepr_wrong4 : ¬SafeReprL (fun a => do let t ← reprOr a.1; if (← truthM (dflt a.2 (.bool false))) = true ∧ 80 < t.length then return .str (t.take 80 ++ cs " [truncated]...") else return .str t) := safeRepr_wrong (.obj 1) (some (.bool true)) (says 80) (by decide +kernel)
/-- Another text behind it -/
theorem safeRepr_wrong5 : ¬SafeReprL (fun a => do match ← safeReprA a.1 a.2 with | .str t => (if t.length = 95 then return .str (t.take 80 ++ cs "...") else return .str t) | v => return v) := safeRepr_wrong (.obj 1) (some (.bool true)) (says 81) (by decide +kernel)

/-! ### strclass -/
def StrclassL : (V → M V) → Prop := Obeys StrclassAt
theorem strclass_law : StrclassL strclassU := obeys fun _ _ _ _ => strclass_iff
theorem strclass_wrong {p} (v w) (d : look [] (p v w ab) ≠ look [] (strclassU v w ab)) : ¬StrclassL p := not_obeys (At := StrclassAt) (fun _ _ _ _ => strclass_iff) [] v w ab d
/-- `__name__` -/
theorem strclass_wrong1 : ¬StrclassL (fun c => do let m ← strM (← readP c "__module__"); let q ← strM (← readP c "__name__"); return .str (m ++ (cs "." ++ q))) := strclass_wrong (.obj 1) (tell [.ok (st "m"), .ok (st "C")]) (by decide +kernel)
/-- `__qualname__` alone -/
theorem strclass_wrong2 : ¬StrclassL (fun c => readP c "__qualname__") := strclass_wrong (.obj 1) (tell [.ok (st "m"), .ok (st "C")]) (by decide +kernel)
/-- A colon -/
theorem strclass_wrong3 : ¬StrclassL (fun c => do let m ← strM (← readP c "__module__"); let q ← strM (← readP c "__qualname__"); return .str (m ++ (cs ":" ++ q))) := strclass_wrong (.obj 1) (tell [.ok (st "m"), .ok (st "C")]) (by decide +kernel)
/-- An object without a module has no part for it. -/
theorem strclass_wrong4 : ¬StrclassL (fun c => tryX (strclassU c) ["AttributeError"] fun _ => return st "?") := strclass_wrong (.int 5) w0 (by decide +kernel)

/-! ### _common_shorten_repr -/
def CommonShortenL : (List V → M V) → Prop := Obeys CommonShortenAt
theorem commonShorten_law : CommonShortenL commonShorten := obeys fun _ _ _ _ => commonShorten_iff
theorem commonShorten_wrong {p} (l w) (d : look [] (p l w ab) ≠ look [] (commonShorten l w ab)) : ¬CommonShortenL p := not_obeys (At := CommonShortenAt) (fun _ _ _ _ => commonShorten_iff) [] l w ab d
/-- Two objects with these texts -/
def twoSay (a b : T) : World := tell [.ok (.str a), .ok (.str b)]
/-- Never shortened -/
theorem commonShorten_wrong1 : ¬CommonShortenL (fun l => do return texts (← reprAll l)) := commonShorten_wrong [.obj 1, .obj 2] (twoSay (times 81) (times 81)) (by decide +kernel)
/-- Each text is shortened alone. -/
theorem commonShorten_wrong2 : ¬CommonShortenL (fun l => do let l ← reprAll l; return texts (← shortenAll 0 [] l)) := commonShorten_wrong [.obj 1, .obj 2] (twoSay (times 90) (times 90)) (by decide +kernel)
/-- Of the prefix 5 characters are left at its end in each case. -/
theorem commonShorten_wrong3 : ¬CommonShortenL (fun l => do let l ← reprAll l; let p ← commonPrefix l; let q ← shorten p 5 5; return texts (← shortenAll p.length q l)) := commonShorten_wrong [.obj 1, .obj 2] (twoSay (times 90) (times 90)) (by decide +kernel)
/-- With no arguments nothing -/
theorem commonShorten_wrong4 : ¬CommonShortenL (fun l => if l = [] then return .nil else commonShorten l) := commonShorten_wrong [] w0 (by decide +kernel)
/-- 80 characters are too long. -/
theorem commonShorten_wrong5 : ¬CommonShortenL (fun l => do let t ← reprAll l; if longest t = 80 then return texts (t.map (·.take 79)) else return texts t) := commonShorten_wrong [.obj 1] (tell [.ok (.str (times 80))]) (by decide +kernel)
/-- The rests keep all their characters. -/
theorem commonShorten_wrong6 : ¬CommonShortenL (fun l => do let l ← reprAll l; let p ← commonPrefix l; let q ← shorten p 5 5; return texts (l.map fun t => q ++ t.drop p.length)) := commonShorten_wrong [.obj 1, .obj 2] (twoSay (times 90) (times 90 98)) (by decide +kernel)

/-! ### three_way_cmp -/
def ThreeWayL : (V × V → M V) → Prop := Obeys fun a => ThreeWayAt a.1 a.2
theorem threeWay_law : ThreeWayL fun a => threeWay a.1 a.2 := obeys fun _ _ _ _ => threeWay_iff
theorem threeWay_wrong {p} (a b w) (d : look [] (p (a, b) w ab) ≠ look [] (threeWay a b w ab)) : ¬ThreeWayL p := not_obeys (f := fun a : V × V => threeWay a.1 a.2) (fun _ _ _ _ => threeWay_iff) [] (a, b) w ab d
/-- The other sign -/
theorem threeWay_wrong1 : ¬ThreeWayL (fun a => threeWay a.2 a.1) := threeWay_wrong (.int 1) (.int 2) w0 (by decide +kernel)
/-- True and False -/
theorem threeWay_wrong2 : ¬ThreeWayL (fun a => cmpM ">" a.1 a.2) := threeWay_wrong (.int 2) (.int 1) w0 (by decide +kernel)
/-- x - y -/
theorem threeWay_wrong3 : ¬ThreeWayL (fun a => minusM a.1 a.2) := threeWay_wrong (.int 5) (.int 1) w0 (by decide +kernel)
/-- `<` is asked first. -/
theorem threeWay_wrong4 : ¬ThreeWayL (fun a => do let l ← cmpM "<" a.1 a.2; let g ← cmpM ">" a.1 a.2; minusM g l) := threeWay_wrong (.obj 1) (.obj 2) (tell [yes, no]) (by decide +kernel)

/-! ### _dedupe_sorted -/
def DedupeL : (V → M V) → Prop := Obeys DedupeAt
theorem dedupe_law : DedupeL dedupeU := obeys fun _ _ _ _ => dedupeU_iff
theorem dedupe_wrong {p} (v w) (d : look [] (p v w ab) ≠ look [] (dedupeU v w ab)) : ¬DedupeL p := not_obeys (At := DedupeAt) (fun _ _ _ _ => dedupeU_iff) [] v w ab d
/-- Each member once, wherever it stands -/
theorem dedupe_wrong1 : ¬DedupeL (fun v => do let l ← iterM v; newM 0 (V.list (chainKeys [] l))) := dedupe_wrong (listV [.int 1, .int 2, .int 1]) w0 (by decide +kernel)
/-- `not (last == item)` -/
theorem dedupe_wrong2 : ¬DedupeL (fun v => altered (renamed "!=" fun c => { c with fn := cs "==" }) (dedupeU v)) := dedupe_wrong (listV [.obj 1, .obj 2]) w0 (by decide +kernel)
/-- The list itself when there is nothing to take out -/
theorem dedupe_wrong3 : ¬DedupeL (fun v => do if (← dedupe v) = (itemsU v).getD [] then return v else dedupeU v) := dedupe_wrong (listV [.int 1]) w0 (by decide +kernel)
/-- The last of equal members -/
theorem dedupe_wrong4 : ¬DedupeL (fun v => do let l ← iterM v; newM 0 (V.list (chainKeys [] l.reverse).reverse)) := dedupe_wrong (listV [.int 1, .bool true]) w0 (by decide +kernel)

/-! ### sorted_list_difference -/
abbrev Turns := Nat → World → S → Option (R V)
def SortedL (x z : V) (p : Turns) : Prop := LoopFrom (SortedStepAt x z) sortedFrom p
theorem sorted_law (x z) : SortedL x z fun n => loopM (sortedStep x z) n sortedFrom := loop_from sortedStep_iff _
theorem sorted_wrongAt {x z} {p : Loop Sd} (n w) (d : (seen [] (p n sortedFrom w ab)).isSome = true ∧ (seen [] (loopM (sortedStep x z) n sortedFrom w ab)).isSome = true ∧ seen [] (p n sortedFrom w ab) ≠ seen [] (loopM (sortedStep x z) n sortedFrom w ab)) : ¬SortedL x z fun n => p n sortedFrom := loop_wrong sortedStep_iff [] n sortedFrom w ab d
def ints (l : List Int) : V := listV (l.map .int)
/-- A member that comes twice is told twice. -/
theorem sorted_wrong1 : ¬SortedL (ints [1, 1, 2]) (ints [2]) fun n => loopM (fun c => match c with | (.left _, i, j, m, u) => return .inl (.top, i, j, m, u) | c => sortedStep (ints [1, 1, 2]) (ints [2]) c) n sortedFrom := sorted_wrongAt 12 w0 (by decide +kernel)
/-- The rest is not looked at. -/
theorem sorted_wrong2 : ¬SortedL (ints [1, 2]) (ints []) fun n => loopM (fun c => do match ← sortedStep (ints [1, 2]) (ints []) c with | .inr _ => return .inr (V.list [← newM 0 (V.list c.2.2.2.1), ← newM 1 (V.list c.2.2.2.2)]) | c => return c) n sortedFrom := sorted_wrongAt 12 w0 (by decide +kernel)
/-- The two answers the other way round -/
theorem sorted_wrong3 : ¬SortedL (ints [1]) (ints [2]) fun n => loopM (sortedStep (ints [2]) (ints [1])) n sortedFrom := sorted_wrongAt 12 w0 (by decide +kernel)
/-- Without the finally: j stays behind an exception of the first inner loop, which is that of the end of `expected`. -/
theorem sorted_wrong4 : ¬SortedL (ints [1]) (ints [1]) fun n => loopM (fun c => match c with
    | (.both e _, i, j, m, u) => do match ← tryE (stillEq (ints [1]) i e) ["IndexError"] with | .inl _ => finish (ints [1]) (ints [1]) i j m u | .inr _ => return .inl (.top, i, j, m, u)
    | c => sortedStep (ints [1]) (ints [1]) c) n sortedFrom := sorted_wrongAt 12 w0 (by decide +kernel)
/-- An IndexError of a comparison is the caller's. -/
theorem sorted_wrong5 : ¬SortedL (listV [.obj 1]) (listV [.obj 2]) fun n => loopM (fun c => match c with | (.top, i, j, _, _) => do let _ ← heads (listV [.obj 1]) (listV [.obj 2]) i j; sortedStep (listV [.obj 1]) (listV [.obj 2]) c | c => sortedStep (listV [.obj 1]) (listV [.obj 2]) c) n sortedFrom :=
  sorted_wrongAt 12 (tell [.error (builtinX "IndexError" ["LookupError"])]) (by decide +kernel)
/-- `e != a` for `e > a` -/
theorem sorted_wrong6 : ¬SortedL (listV [.obj 1]) (listV [.obj 2]) fun n s0 st => loopM (fun c => altered (renamed ">" fun c => { c with fn := cs "!=" }) (sortedStep (listV [.obj 1]) (listV [.obj 2]) c)) n sortedFrom s0 st := sorted_wrongAt 12 (tell [no, yes]) (by decide +kernel)

/-! ### unorderable_list_difference -/
def UnorderL (n m : String) (p : Turns) : Prop := LoopFrom (UnorderStepAt n m) [] p
theorem unorder_law (n m) : UnorderL n m fun k => loopM (unorderStep n m) k [] := loop_from unorderStep_iff _
def unNs : List String := ["a", "b"]
theorem unorder_wrongAt {p : Loop (List V)} (m w) (x z) (d : (seen unNs (p 9 [] w (have_ [("a", x), ("b", z)]))).isSome = true ∧ (seen unNs (loopM (unorderStep "a" m) 9 [] w (have_ [("a", x), ("b", z)]))).isSome = true ∧ seen unNs (p 9 [] w (have_ [("a", x), ("b", z)])) ≠ seen unNs (loopM (unorderStep "a" m) 9 [] w (have_ [("a", x), ("b", z)]))) : ¬UnorderL "a" m fun k => p k [] :=
  loop_wrong unorderStep_iff unNs 9 [] w _ d
/-- The missing ones in the order of the list: they come from its end. -/
theorem unorder_wrong1 : ¬UnorderL "a" "b" fun k => loopM (fun c => do match ← unorderStep "a" "b" c with | .inl d => return .inl (if d.length = c.length then c else d.getLastD .none :: c) | .inr v => return .inr v) k [] := unorder_wrongAt "b" w0 (ints [1, 2]) (ints []) (by decide +kernel)
/-- A copy of the second list -/
theorem unorder_wrong2 : ¬UnorderL "a" "b" fun k => loopM (fun c => do match ← unorderStep "a" "b" c with | .inr (.cons a (.cons b .nil)) => return .inr (V.list [a, ← newM 1 (inner b)]) | r => return r) k [] := unorder_wrongAt "b" w0 (ints []) (ints [1]) (by decide +kernel)
/-- The caller's first list stays as it is. -/
theorem unorder_wrong3 : ¬UnorderL "a" "b" fun k w s => (loopM (unorderStep "a" "b") k [] w s).map fun r => (r.1, r.2.put [(cs "a", (s.attrs (cs "a")).getD .none)]) := unorder_wrongAt (p := fun k c w s => (loopM (unorderStep "a" "b") k c w s).map fun r => (r.1, r.2.put [(cs "a", (s.attrs (cs "a")).getD .none)])) "b" w0 (ints [1]) (ints [1]) (by decide +kernel)
/-- All equal members are taken off. -/
theorem unorder_wrong4 : ¬UnorderL "a" "b" fun k => loopM (fun c => do let r ← unorderStep "a" "b" c; match r with | .inl _ => do set "b" (ints []); return r | _ => return r) k [] := unorder_wrongAt "b" w0 (ints [1]) (ints [1, 1]) (by decide +kernel)
/-- `except TypeError`: the ValueError of remove comes out. -/
theorem unorder_wrong5 : ¬UnorderL "a" "b" fun k => loopM (fun c => do match ← popM "a" with | none => unorderStep "a" "b" c | some x => do let _ ← removeIn "b" x; return .inl c) k [] := unorder_wrongAt "b" w0 (ints [1]) (ints []) (by decide +kernel)
/-- One list for both: its last member is taken off before it is looked for. -/
theorem unorder_wrong6 : ¬UnorderL "a" "a" fun k => loopM (fun (_ : List V) => do let v ← heldM "a" (unboundX "a"); set "a" (ints []); return .inr (V.list [← newM 0 .nil, v])) k [] := unorder_wrongAt "a" w0 (ints [1, 2, 2]) (ints []) (by decide +kernel)

/-! ### _count_diff_all_purpose -/
def CountAllL : (V × V → M V) → Prop := Obeys fun a => CountAllAt a.1 a.2
theorem countAll_law : CountAllL fun a => countAll a.1 a.2 := obeys fun _ _ _ _ => countAll_iff
theorem countAll_wrong {p} (a b w) (d : look [] (p (a, b) w ab) ≠ look [] (countAll a b w ab)) : ¬CountAllL p := not_obeys (f := fun a : V × V => countAll a.1 a.2) (fun _ _ _ _ => countAll_iff) [] (a, b) w ab d
/-- The lists the other way round -/
theorem countAll_wrong1 : ¬CountAllL (fun a => countAll a.2 a.1) := countAll_wrong (ints [1]) (ints [2]) w0 (by decide +kernel)
/-- Only what the first list has -/
theorem countAll_wrong2 : ¬CountAllL (fun a => do let s ← iterM a.1; let t ← iterM a.2; let r ← pass1 (.obj 0) s.length (s.map some) (t.map some) []; newM 1 (V.list r.2)) := countAll_wrong (ints []) (ints [2]) w0 (by decide +kernel)
/-- Equal counts are told too. -/
theorem countAll_wrong3 : ¬CountAllL (fun a => do let s ← iterM a.1; newM 1 (V.list (s.map fun e => mismatch 1 1 e))) := countAll_wrong (ints [1]) (ints [1]) w0 (by decide +kernel)
/-- An object that is equal to all is not asked for the places that are out. -/
theorem countAll_wrong4 : ¬CountAllL (fun a => do let s ← iterM a.1; let _ ← iterM a.2; let r ← s.mapM (fun e => do let _ ← eqM e e; return mismatch 1 0 e); newM 1 (V.list r)) := countAll_wrong (listV [.obj 1, .obj 2]) (ints []) (tell [yes, no, yes, yes]) (by decide +kernel)
/-- A member that is not equal to itself is no difference: it is one with the counts 0 and 0. -/
theorem countAll_wrong5 : ¬CountAllL (fun a => do let v ← countAll a.1 a.2; match (inner v).members with | some l => newM 1 (V.list (l.filter fun x => decide (x.members.map (·.take 2) ≠ some [.int 0, .int 0]))) | none => return v) := countAll_wrong (ints []) (listV [.obj 1]) (tell [no]) (by decide +kernel)

/-! ### _count_diff_hashable -/
def CountHashL : (V × V → M V) → Prop := Obeys fun a => CountHashAt a.1 a.2
theorem countHash_law : CountHashL fun a => countHash a.1 a.2 := obeys fun _ _ _ _ => countHash_iff
theorem countHash_wrong {p} (w) (d : look [] (p (.obj 1, .obj 2) w ab) ≠ look [] (countHash (.obj 1) (.obj 2) w ab)) : ¬CountHashL p := not_obeys (f := fun a : V × V => countHash a.1 a.2) (fun _ _ _ _ => countHash_iff) [] (.obj 1, .obj 2) w ab d
/-- Two counters 3 and 4: the first has 7 twice, the second 7 once and 8 once. -/
def counters : World := tell [o 3, o 4, o 5, .ok (V.list [V.list [.int 7, .int 2]]), o 6, .ok (.int 1), o 5, .ok (V.list [V.list [.int 7, .int 1], V.list [.int 8, .int 1]]), yes, no]
/-- What only the second list has is left out. -/
theorem countHash_wrong1 : ¬CountHashL (fun a => do let s ← call "Counter" [a.1]; let t ← call "Counter" [a.2]; let l ← iterM (← callV (← readP s "items")); newM 0 (V.list (← hash1 t l []))) := countHash_wrong counters (by decide +kernel)
/-- `t[elem]` -/
theorem countHash_wrong2 : ¬CountHashL (fun a => altered (fun c => if c.args.length = 3 then { c with args := c.args.take 2 } else c) (countHash a.1 a.2)) := countHash_wrong counters (by decide +kernel)
/-- The counts the other way round -/
theorem countHash_wrong3 : ¬CountHashL (fun a => do let v ← countHash a.1 a.2; match (inner v).members with | some l => newM 0 (V.list (l.map fun x => match x with | .cons a (.cons b r) => .cons b (.cons a r) | x => x)) | none => return v) := countHash_wrong counters (by decide +kernel)
/-- `if elem in s` -/
theorem countHash_wrong4 : ¬CountHashL (fun a w s => countHash a.1 a.2 { w with run := fun c s => if c.fn = cs "in" then ((w.run c s).1.map fun v => .bool (!v.tru), (w.run c s).2) else w.run c s } s) := countHash_wrong counters (by decide +kernel)

/-! ### What Lib/unittest/case.py gets from them -/
def gave (r : R V) : Except X V × (T → Option V) := (r.1, r.2.attrs)
/-- The outside of case.py, whose calls of the helpers are these functions; everything else, and what they ask, is asked of w. -/
def linked (w : World) : World := { w with run := fun c s =>
  match c.args, c.kw with
  | [v], [] => if c.fn = cs "safe_repr" then gave (safeReprA v none w s) else if c.fn = cs "strclass" then gave (strclassU v w s) else if c.fn = cs "_common_shorten_repr" then gave (commonShorten [v] w s) else w.run c s
  | [v], [(n, o)] => if c.fn = cs "safe_repr" ∧ n = cs "short" then gave (safeReprA v (some o) w s) else w.run c s
  | [a, b], [] => if c.fn = cs "_common_shorten_repr" then gave (commonShorten [a, b] w s) else if c.fn = cs "_count_diff_all_purpose" then gave (countAll a b w s) else if c.fn = cs "_count_diff_hashable" then gave (countHash a b w s) else w.run c s
  | _, _ => w.run c s }
theorem ok_inv {α β : Type} {m : R α} {k : α → S → R β} {b s} (h : Then m k = (.ok b, s)) : ∃ a s', m = (.ok a, s') ∧ k a s' = (.ok b, s) := by
  rcases m with ⟨e | a, s'⟩
  · cases h
  · exact ⟨a, s', rfl, h⟩
/-- A Mismatch with two counts -/
def IsMismatch (v : V) : Prop := ∃ (m n : Nat) (e : V), v = mismatch m n e
theorem pass1_ok {nul w} : ∀ {n s t r st t' r' st'}, (∀ v ∈ r, IsMismatch v) → pass1 nul n s t r w st = (.ok (t', r'), st') → ∀ v ∈ r', IsMismatch v
  | 0, _, _, _, _, _, _, _, h, q => by unfold pass1 at q; cases q; exact h
  | n + 1, s, t, r, st, t', r', st', h, q => by
    unfold pass1 at q
    rcases s with _ | ⟨_ | e, s⟩
    · cases q; exact h
    · exact pass1_ok h q
    · dsimp only at q; simp only [bind_run] at q
      obtain ⟨⟨s1, m⟩, _, _, q⟩ := ok_inv q
      obtain ⟨⟨t1, n1⟩, _, _, q⟩ := ok_inv q
      dsimp only at q; rw [ite_run] at q
      split at q
      · refine pass1_ok (fun v hv => ?_) q
        rcases List.mem_append.1 hv with hv | hv
        · exact h v hv
        · exact ⟨m, n1, e, by simpa using hv⟩
      · exact pass1_ok h q
theorem pass2_ok {nul w} : ∀ {n t r st r' st'}, (∀ v ∈ r, IsMismatch v) → pass2 nul n t r w st = (.ok r', st') → ∀ v ∈ r', IsMismatch v
  | 0, _, _, _, _, _, h, q => by unfold pass2 at q; cases q; exact h
  | n + 1, t, r, st, r', st', h, q => by
    unfold pass2 at q
    rcases t with _ | ⟨_ | e, t⟩
    · cases q; exact h
    · exact pass2_ok h q
    · dsimp only at q; simp only [bind_run] at q
      obtain ⟨⟨t1, n1⟩, _, _, q⟩ := ok_inv q
      refine pass2_ok (fun v hv => ?_) q
      rcases List.mem_append.1 hv with hv | hv
      · exact h v hv
      · exact ⟨0, n1, e, by simpa using hv⟩
theorem members_list : ∀ l : List V, (V.list l).members = some l | [] => rfl | x :: l => by unfold V.list V.members; rw [members_list l]; rfl
/-- What case.py gets when it calls the helpers, with their own bodies behind the calls: its `safe` is the text of safe_repr, strclass is a text, two values shortened are texts, at least one, and the answer of _count_diff_all_purpose is a list of which each member is a Mismatch of two counts, as assertCountEqual reads it. -/
def HelpersMeet : Prop := ∀ (w : World) (s : S),
  (∀ v, (safe v (linked w) s).1 = (safeRepr v (.bool false) w s).1) ∧
  (∀ c, (do strM (← call "strclass" [c]) : M T) (linked w) s = Then ((linked w).ask "strclass" [c] s) (fun r s => strM r (linked w) s) ∧ ∀ r s', strclassU c w s = (.ok r, s') → ((linked w).ask "strclass" [c] s).1 = .ok r ∧ ∃ t, r = .str t) ∧
  (∀ a b r s', commonShorten [a, b] w s = (.ok r, s') → ((linked w).ask "_common_shorten_repr" [a, b] s).1 = .ok r ∧ ∃ l, l ≠ [] ∧ r = texts l) ∧
  ∀ a b r s', countAll a b w s = (.ok r, s') → ((linked w).ask "_count_diff_all_purpose" [a, b] s).1 = .ok r ∧ ∃ l, (inner r).members = some l ∧ ∀ v ∈ l, IsMismatch v
theorem shortenAll_len {n p w} : ∀ {l r s s'}, shortenAll n p l w s = (.ok r, s') → r.length = l.length
  | [], _, _, _, h => by unfold shortenAll at h; cases h; rfl
  | t :: l, r, s, s', h => by
    unfold shortenAll at h; simp only [bind_run] at h
    obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨_, _, h1, h⟩ := ok_inv h
    cases h; simp [shortenAll_len h1]
theorem helpersMeet : HelpersMeet := by
  refine fun w s => ⟨fun v => ?_, fun c => ⟨rfl, fun r s' h => ⟨?_, ?_⟩⟩, fun a b r s' h => ⟨?_, ?_⟩, fun a b r s' h => ⟨?_, ?_⟩⟩
  · have e : (linked w).ask "safe_repr" [v] s = ((safeReprU v (.bool false) w s).1, ⟨(safeReprU v (.bool false) w s).2.attrs, s.log ++ [⟨cs "safe_repr", [v], []⟩]⟩) := rfl
    unfold safe; rw [bind_run]; show (Then ((linked w).ask "safe_repr" [v] s) _).1 = _
    rw [e]; unfold safeReprU; rw [bind_run]
    rcases safeRepr v (.bool false) w s with ⟨_ | _, _⟩ <;> rfl
  · show (strclassU c w s).1 = _; rw [h]
  · unfold strclassU at h; simp only [bind_run] at h
    obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨_, _, _, h⟩ := ok_inv h
    cases h; exact ⟨_, rfl⟩
  · show (commonShorten [a, b] w s).1 = _; rw [h]
  · unfold commonShorten at h; rw [bind_run] at h
    obtain ⟨l, _, _, h⟩ := ok_inv h
    rw [ite_run] at h; split at h
    · cases h
    · next hl =>
      rw [ite_run] at h; split at h
      · cases h; exact ⟨l, hl, rfl⟩
      · rw [bind_run] at h; obtain ⟨p, _, _, h⟩ := ok_inv h
        rw [ite_run] at h; split at h
        · rw [ite_run] at h; split at h
          · rw [bind_run] at h; obtain ⟨q, _, _, h⟩ := ok_inv h; cases h; exact ⟨_, by simpa using hl, rfl⟩
          · cases h
        · simp only [bind_run] at h; obtain ⟨q, _, _, h⟩ := ok_inv h; obtain ⟨z, _, h1, h⟩ := ok_inv h
          cases h; exact ⟨z, fun q => hl (by have := shortenAll_len h1; rw [q] at this; exact List.eq_nil_of_length_eq_zero this.symm), rfl⟩
  · show (countAll a b w s).1 = _; rw [h]
  · unfold countAll at h; simp only [bind_run, newM_run, then_ok] at h
    obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨_, _, _, h⟩ := ok_inv h; obtain ⟨⟨t, r1⟩, _, h1, h⟩ := ok_inv h; obtain ⟨r2, _, h2, h⟩ := ok_inv h
    cases h
    refine ⟨r2, ?_, pass2_ok (pass1_ok (by simp) h1) h2⟩
    show (inner (newV _ 1 (V.list r2))).members = _
    exact members_list r2
end PyLean.TextLibs.Pdb.Out.Dt.Ut
