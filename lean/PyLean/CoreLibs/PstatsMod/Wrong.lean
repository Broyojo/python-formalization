import PyLean.CoreLibs.PstatsMod.Unique

/-! Lib/pstats.py: wrong versions of the functions, each refused by the law of its function. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

instance instDecExc {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

def fa : Func := ⟨tx "/x/a.py", 1, tx "f"⟩
def fb : Func := ⟨tx "/y/a.py", 1, tx "f"⟩
def fc : Func := ⟨tx "b.py", 2, tx "g"⟩
def en (n : Int) (t : Int) (c : Callers) : Entry := ⟨n, n, .i t, .i (2 * t), c⟩

/-! ### Names and numbers -/

/-- A line of 4301 digits, the least one that no text can have -/
def huge : Int := (limit : Int)
theorem long_huge : Long huge := by decide +kernel
def fh : Func := ⟨tx "h.py", huge, tx "h"⟩
/-- Braces are forgotten. -/
def wStd1 (f : Func) : R Txt := if f.file = tx "~" ∧ f.line = 0 then .ok f.name else stdR f
/-- The line of `~` is not looked at. -/
def wStd2 (f : Func) : R Txt := if f.file = tx "~" then stdR { f with line := 0 } else stdR f
/-- Only the `<` in front is asked for. -/
def wStd3 (f : Func) : R Txt := if f.file = tx "~" ∧ f.line = 0 ∧ f.name.head? = some 60 then .ok (123 :: ((f.name.drop 1).dropLast ++ [125])) else stdR f
/-- A line of any size is written out. -/
def wStd4 (f : Func) : R Txt := .ok (stdString f)
theorem wStd1_no : ¬StdStringLaw wStd1 := fun h => absurd (h.builtin (tx "x")) (by decide +kernel)
theorem wStd2_no : ¬StdStringLaw wStd2 := fun h => absurd (h.other ⟨tx "~", 1, tx "f"⟩ (by decide) (by decide +kernel)) (by decide +kernel)
theorem wStd3_no : ¬StdStringLaw wStd3 := fun h => by
  have := h.builtinOther (tx "<a") (fun x e => by have := congrArg List.getLast? e; rw [← List.cons_append, List.getLast?_append] at this; exact absurd (show some 97 = some 62 from this) (by decide))
  revert this; decide +kernel
theorem wStd4_no : ¬StdStringLaw wStd4 := fun h => by have := h.long fh long_huge; cases this
def wStrip1 (f : Func) : Func := f
/-- No file at all -/
def wStrip2 (f : Func) : Func := { f with file := [] }
/-- The line is lost. -/
def wStrip3 (f : Func) : Func := { stripPath f with line := 0 }
theorem wStrip1_no : ¬StripPathLaw wStrip1 := fun h => (h fa).2.2.1 (by decide)
theorem wStrip2_no : ¬StripPathLaw wStrip2 := fun h => by
  rcases (h fc).2.2.2 with e | ⟨p, e⟩
  · revert e; decide
  · have := congrArg List.getLast? e
    rw [show (47 :: (wStrip2 fc).file) = [47] from rfl, List.getLast?_append] at this; exact absurd (show some 121 = some 47 from this) (by decide)
theorem wStrip3_no : ¬StripPathLaw wStrip3 := fun h => absurd (h fa).1 (by decide)
/-- Not padded -/
def wF1 (x : Num) : Txt := fix3 x
/-- Cut off in place of rounded -/
def wF2 (x : Num) : Txt := let m := (x.toF.abs.toRat * 1000).floor.toNat; rjust 8 (digits (m / 1000) ++ [46, 48 + m / 100 % 10, 48 + m / 10 % 10, 48 + m % 10])
/-- The sign is lost. -/
def wF3 (x : Num) : Txt := f8 (.f x.toF.abs)
theorem nearest_fun {q : Rat} {m n : Nat} (h : Nearest q m) (h' : Nearest q n) : m = n := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have a1 : (m : Rat) ≤ ((n + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
  have a2 : (n : Rat) ≤ ((m + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
  rw [Rat.natCast_le_natCast] at a1 a2
  rcases Nat.lt_trichotomy m n with h | h | h
  · have e : n = m + 1 := by omega
    subst e; rw [Rat.natCast_add] at g1 g2 g3
    have := h3 (.inl (by grind)); have := g3 (.inr (by grind)); omega
  · exact h
  · have e : m = n + 1 := by omega
    subst e; rw [Rat.natCast_add] at h1 h2 h3
    have := h3 (.inr (by grind)); have := g3 (.inl (by grind)); omega
theorem thousandths_fun {b m t t'} (h : Thousandths b m t) (h' : Thousandths b m t') : t = t' := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨a', b', c', d', g1, g2, g3, g4, rfl⟩ := h'
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  have e3 : c = c' := by omega
  have e4 : d = d' := by omega
  subst e1 e2 e3 e4; rfl
theorem fixed_fun {x t t'} (h : Fixed x t) (h' : Fixed x t') : t = t' := by
  have ni : x.toF.isNaN = true → x.toF.isInf = true → False := fun a b => by rw [F64.isNaN_eq] at a; rw [F64.isInf_eq] at b; omega
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, m, h1, h2⟩ <;> rcases h' with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, n, g1, g2⟩
  · rfl
  · exact (ni h g).elim
  · rw [F64.isNaN_false_of_finite g] at h; cases h
  · exact (ni g h).elim
  · rfl
  · rw [F64.isInf_false_of_finite g] at h; cases h
  · rw [F64.isNaN_false_of_finite h] at g; cases g
  · rw [F64.isInf_false_of_finite h] at g; cases g
  · obtain rfl := nearest_fun h1 g1; exact thousandths_fun h2 g2
/-- The law of `f8` has one solution. -/
theorem f8_one {f} (h : F8Law f) (x : Num) : f x = f8 x := by
  obtain ⟨t, h1, h2⟩ := h x
  obtain ⟨t', g1, g2⟩ := f8_law x
  rw [h2, g2, fixed_fun h1 g1]
theorem wF1_no : ¬F8Law wF1 := fun h => absurd (f8_one h (.i 1)) (by decide +kernel)
theorem wF2_no : ¬F8Law wF2 := fun h => absurd (f8_one h (.f (F64.ofRat (3 / 2000)))) (by decide +kernel)
theorem wF3_no : ¬F8Law wF3 := fun h => absurd (f8_one h (.i (-1))) (by decide +kernel)

/-! ### Callers and entries -/

/-- `f(target, source)` is fixed by the law. -/
theorem addCallers_one {f} (h : AddCallersLaw f) (t s : Callers) (ht : t.keys.Nodup) (hs : s.keys.Nodup) :
    (∀ e, addCallers t s = .error e → f t s = .error e) ∧ ∀ r, addCallers t s = .ok r → ∃ r', f t s = .ok r' ∧ r'.keys = r.keys ∧ ∀ k, r'.get k = r.get k := by
  refine ⟨fun e he => (h.fails t s e ht hs).2 ((addCallers_law.fails t s e ht hs).1 he), fun r hr => ?_⟩
  rcases hf : f t s with e | r'
  · have := (addCallers_law.fails t s e ht hs).2 ((h.fails t s e ht hs).1 hf); rw [hr] at this; cases this
  · obtain ⟨h1, h2⟩ := h.ok t s r' ht hs hf
    obtain ⟨g1, g2⟩ := addCallers_law.ok t s r ht hs hr
    refine ⟨r', rfl, h1.trans g1.symm, fun k => ?_⟩
    have a := h2 k; have b := g2 k
    rcases hx : t.get k with _ | x <;> rcases hy : s.get k with _ | y <;> rw [hx, hy] at a b <;> unfold At at a b
    · rw [a, b]
    · rw [a, b]
    · rw [a, b]
    · obtain ⟨w, a1, a2⟩ := a; obtain ⟨w', b1, b2⟩ := b
      rw [a1, b1]; cases a2 <;> cases b2 <;> rfl
/-- The source takes the place of the target's. -/
def wAC1 (t s : Callers) : R Callers := .ok (s.foldl (fun d p => d.set p.1 p.2) t)
/-- What only the source has is left out. -/
def wAC2 (t s : Callers) : R Callers := addCallers t (s.filter fun p => decide (p.1 ∈ t.keys))
/-- An exception gives the target. -/
def wAC3 (t s : Callers) : R Callers := match addCallers t s with | .ok r => .ok r | .error _ => .ok t
def getOf (r : R Callers) (k : Func) : Option Caller := match r with | .ok d => d.get k | .error _ => none
theorem addCallers_get {f} (h : AddCallersLaw f) (t s : Callers) (ht : t.keys.Nodup) (hs : s.keys.Nodup) (k : Func) : getOf (f t s) k = getOf (addCallers t s) k := by
  obtain ⟨h1, h2⟩ := addCallers_one h t s ht hs
  rcases hr : addCallers t s with e | r
  · rw [h1 e hr]
  · obtain ⟨r', a, _, b⟩ := h2 r hr; rw [a]; exact b k
theorem wAC1_no : ¬AddCallersLaw wAC1 := fun h => absurd (addCallers_get h [(fa, .calls 1)] [(fa, .calls 2)] (by decide) (by decide) fa) (by decide)
theorem wAC2_no : ¬AddCallersLaw wAC2 := fun h => absurd (addCallers_get h [] [(fa, .calls 2)] (by decide) (by decide) fa) (by decide)
theorem wAC3_no : ¬AddCallersLaw wAC3 := fun h => absurd (addCallers_get h [(fa, .calls 1)] [(fa, .prof 1 1 (.i 0) (.i 0))] (by decide) (by decide) fa) (by decide)
def okOf {α : Type} : R α → Option α | .ok a => some a | .error _ => none
theorem addFunc_one {f} (h : AddFuncLaw f) (t s : Entry) : f t s = addFuncStats t s := by
  obtain ⟨h1, h2⟩ := h t s
  obtain ⟨g1, g2⟩ := addFunc_law t s
  rcases hc : addCallers t.callers s.callers with e | c
  · rw [h2 e hc, g2 e hc]
  · obtain ⟨r, a, a1, a2, a3, a4, a5⟩ := h1 c hc
    obtain ⟨r', b, b1, b2, b3, b4, b5⟩ := g1 c hc
    rw [a, b]; cases r; cases r'; simp_all
def wAF1 (t s : Entry) : R Entry := (addFuncStats t s).map fun r => { r with cc := r.nc, nc := r.cc }
def wAF2 (t s : Entry) : R Entry := (addFuncStats t s).map fun r => { r with callers := t.callers }
def wAF3 (t s : Entry) : R Entry := (addFuncStats t s).map fun r => { r with ct := t.ct }
theorem wAF1_no : ¬AddFuncLaw wAF1 := fun h => absurd (addFunc_one h ⟨1, 2, .i 0, .i 0, []⟩ ⟨1, 2, .i 0, .i 0, []⟩) (by decide)
theorem wAF2_no : ¬AddFuncLaw wAF2 := fun h => absurd (addFunc_one h (en 1 1 []) (en 1 1 [(fa, .calls 1)])) (by decide)
theorem wAF3_no : ¬AddFuncLaw wAF3 := fun h => absurd (addFunc_one h (en 1 1 []) (en 1 1 [])) (by decide)
def wC1 (d : Callers) : R Int := .ok d.length
def wC2 (d : Callers) : R Int := match d with | [] => .ok 0 | p :: _ => countCalls [p]
/-- Tuples are passed over. -/
def wC3 (d : Callers) : R Int := countCalls (d.filter fun p => match p.2 with | .calls _ => true | _ => false)
theorem wC1_no : ¬CountLaw wC1 := fun h => absurd ((h [(fa, .calls 2)]).1 [2] rfl) (by decide)
theorem wC2_no : ¬CountLaw wC2 := fun h => absurd ((h [(fa, .calls 2), (fc, .calls 3)]).1 [2, 3] rfl) (by decide)
theorem wC3_no : ¬CountLaw wC3 := fun h => absurd ((h [(fa, .prof 1 1 (.i 0) (.i 0))]).2 ⟨_, List.mem_cons_self .., by simp⟩) (by decide)

/-! ### The object -/

def o1 : Obj := { stats := [(fa, en 3 1 []), (fb, en 4 2 [(fa, .calls 4)]), (fc, en 5 3 [(profiler, .calls 5)])], maxNameLen := 1, fcnList := .list [fc, fa, fb] }
/-- The primitive calls for all calls -/
def wT1 (o : Obj) : Obj × R Unit := ({ (topLevelStats o).1 with totalCalls := o.totalCalls + (o.stats.map (·.2.cc)).sum }, (topLevelStats o).2)
/-- Every function is top-level. -/
def wT2 (o : Obj) : Obj × R Unit := ({ (topLevelStats o).1 with topLevel := o.stats.keys }, (topLevelStats o).2)
/-- The totals start from 0. -/
def wT3 (o : Obj) : Obj × R Unit := topLevelStats { o with totalCalls := 0 }
/-- The last name's length, not the longest -/
def wT4 (o : Obj) : Obj × R Unit := ({ (topLevelStats o).1 with maxNameLen := ((o.stats.getLast?).map fun p => (stdString p.1).length).getD 0 }, (topLevelStats o).2)
def fits (l : Stats) : Stats := l.filter fun p => decide ¬Long p.1.line
/-- A function whose line has too many digits is passed over. -/
def wT5 (o : Obj) : Obj × R Unit := ({ (topLevelStats { o with stats := fits o.stats }).1 with stats := o.stats }, .ok ())
/-- An exception leaves the object as it was. -/
def wT6 (o : Obj) : Obj × R Unit := match topLevelStats o with | (_, .error e) => (o, .error e) | r => r
theorem wT1_no : ¬TopLaw wT1 := fun h => absurd ((h { stats := [(fa, ⟨1, 2, .i 0, .i 0, []⟩)] }).1 (by decide +kernel)).2.1 (by decide +kernel)
theorem wT2_no : ¬TopLaw wT2 := fun h => by
  have := (((h { stats := [(fa, en 1 1 [])] }).1 (by decide +kernel)).2.2.2.2.2.1 fa).1 (by decide +kernel)
  rcases this with h | ⟨e, h, h'⟩
  · revert h; decide
  · rw [List.mem_singleton] at h; cases h; revert h'; decide
theorem wT3_no : ¬TopLaw wT3 := fun h => absurd ((h { totalCalls := 5 }).1 (by decide)).2.1 (by decide +kernel)
theorem wT4_no : ¬TopLaw wT4 := fun h => absurd (((h o1).1 (by decide +kernel)).2.2.2.2.1.2.1 fa (by decide)) (by decide +kernel)
def oh : Obj := { stats := [(fh, en 1 1 [])] }
theorem wT5_no : ¬TopLaw wT5 := fun h => by have := ((h oh).2 [] _ [] rfl (by simp) long_huge).1; cases this
theorem wT6_no : ¬TopLaw wT6 := fun h => absurd ((h oh).2 [] _ [] rfl (by simp) long_huge).2.1 (by decide +kernel)
/-- A function that both have keeps the old entry. -/
def wA1 (o i : Obj) : Obj × R Unit := ({ (addOne o i).1 with stats := o.stats ++ i.stats.filter fun p => decide (p.1 ∉ o.stats.keys) }, .ok ())
/-- The order of the sort stays. -/
def wA2 (o i : Obj) : Obj × R Unit := ({ (addOne o i).1 with fcnList := o.fcnList }, (addOne o i).2)
/-- The lengths are added. -/
def wA3 (o i : Obj) : Obj × R Unit := ({ (addOne o i).1 with maxNameLen := o.maxNameLen + i.maxNameLen }, (addOne o i).2)
/-- An exception is dropped. -/
def wA4 (o i : Obj) : Obj × R Unit := ((addOne o i).1, .ok ())
theorem wA1_no : ¬AddLaw wA1 := fun h => by
  rcases (h { stats := [(fa, en 1 1 [])] } { stats := [(fa, en 1 1 [])] }).2.2 with ⟨_, _, h⟩ | ⟨e, h, _⟩
  · exact absurd (h fa) (by decide)
  · cases h
theorem wA2_no : ¬AddLaw wA2 := fun h => absurd (congrArg Obj.fcnList (h o1 {}).1) (by decide)
theorem wA3_no : ¬AddLaw wA3 := fun h => absurd (congrArg Obj.maxNameLen (h o1 o1).1) (by decide)
theorem wA4_no : ¬AddLaw wA4 := fun h => by
  rcases (h { stats := [(fa, en 1 1 [(fc, .calls 1)])] } { stats := [(fa, en 1 1 [(fc, .prof 1 1 (.i 0) (.i 0))])] }).2.2 with ⟨_, _, h⟩ | ⟨e, h, _⟩
  · exact absurd (h fa) (by decide)
  · cases h
/-- Of functions with the same stripped name the last one counts. -/
def wS1 (o : Obj) : Obj × R Unit := let r := (stripDirs o).1; ({ r with stats := (stripped o.stats).foldl (fun d p => d.set p.1 p.2) [] }, .ok ())
/-- The names of the callers stay. -/
def wS2 (o : Obj) : Obj × R Unit := let r := (stripDirs o).1; ({ r with stats := r.stats.map fun p => (p.1, { p.2 with callers := (o.stats.map (·.2.callers)).flatten }) }, .ok ())
/-- The old longest name stays. -/
def wS3 (o : Obj) : Obj × R Unit := ({ (stripDirs o).1 with maxNameLen := o.maxNameLen }, (stripDirs o).2)
/-- The top-level functions stay. -/
def wS4 (o : Obj) : Obj × R Unit := ({ (stripDirs o).1 with topLevel := o.topLevel }, (stripDirs o).2)
/-- An exception leaves the table as it was. -/
def wS5 (o : Obj) : Obj × R Unit := match stripDirs o with | (_, .error e) => (o, .error e) | r => r
/-- A function whose line has too many digits is lost. -/
def wS6 (o : Obj) : Obj × R Unit := stripDirs { o with stats := fits o.stats }
theorem wS5_no : ¬StripLaw wS5 := fun h => by
  rcases h oh with ⟨h, _⟩ | ⟨e, _, _, a, p, b, h1, _, h2, _⟩
  · revert h; decide +kernel
  · have ha : a = [] := by
      rcases a with _ | ⟨x, a⟩
      · rfl
      · have := congrArg List.length h1; simp [stripped, oh] at this
    subst ha
    have : (wS5 oh).1.stats = [] := (congrArg (fun x : Stats × R Unit => x.1) h2).symm
    revert this; decide +kernel
theorem wS6_no : ¬StripLaw wS6 := fun h => by
  rcases h oh with ⟨_, h, _⟩ | ⟨e, h, _⟩
  · exact h _ (List.mem_singleton.2 rfl) long_huge
  · have : (wS6 oh).2 = .ok () := by decide +kernel
    rw [h] at this; cases this
theorem wS1_no : ¬StripLaw wS1 := fun h => by
  rcases h { stats := [(fa, en 1 1 []), (fb, en 1 1 [])] } with ⟨_, _, _, _, h, _⟩ | ⟨e, h, _⟩
  · exact absurd (h (stripPath fa)) (by decide +kernel)
  · first | cases h | (revert h; decide +kernel)
theorem wS2_no : ¬StripLaw wS2 := fun h => by
  rcases h { stats := [(fa, en 1 1 [(fb, .calls 1)])] } with ⟨_, _, _, _, h, _⟩ | ⟨e, h, _⟩
  · exact absurd (h (stripPath fa)) (by decide +kernel)
  · first | cases h | (revert h; decide +kernel)
theorem wS3_no : ¬StripLaw wS3 := fun h => by
  rcases h { stats := [(fa, en 1 1 [])], maxNameLen := 1 } with ⟨_, _, _, _, _, _, h⟩ | ⟨e, h, _⟩
  · exact absurd (h.2.1 (stripPath fa) (by decide +kernel)) (by decide +kernel)
  · have : (wS3 { stats := [(fa, en 1 1 [])], maxNameLen := 1 }).2 = .ok () := by decide +kernel
    rw [h] at this; cases this
theorem wS4_no : ¬StripLaw wS4 := fun h => by
  rcases h { topLevel := [fa] } with ⟨_, _, _, _, _, h, _⟩ | ⟨e, h, _⟩
  · obtain ⟨b, h1, h2⟩ := (h fa).1 (by decide +kernel)
    have h5 : decide (47 ∈ (stripPath b).file) = decide (47 ∈ fa.file) := by rw [h2]
    have h3 : decide (47 ∈ (stripPath b).file) = false := by simpa using (strip_law b).2.2.1
    rw [h3] at h5; revert h5; decide
  · first | cases h | (revert h; decide +kernel)
def wR1 (o : Obj) : Obj := o
def wR2 (o : Obj) : Obj := { o with fcnList := .list o.stats.keys.reverse }
def wR3 (o : Obj) : Obj := { reverseOrder o with stats := o.stats.reverse }
theorem wR1_no : ¬ReverseLaw wR1 := fun h => absurd ((h o1).1 _ _ rfl) (by decide)
theorem wR2_no : ¬ReverseLaw wR2 := fun h => absurd ((h { stats := [(fa, en 1 1 [])] }).2 rfl) (by decide)
theorem wR3_no : ¬ReverseLaw wR3 := fun h => absurd ((h o1).1 _ _ rfl) (by decide)
/-- The callers themselves in place of the callees -/
def wL1 (o : Obj) : Obj := match o.allCallees with | some (_ :: _) => o | _ => { o with allCallees := some (o.stats.map fun p => (p.1, p.2.callers)) }
/-- Worked out again each time -/
def wL2 (o : Obj) : Obj := calcCallees { o with allCallees := none }
/-- Only functions that are called by one have a dict. -/
def wL3 (o : Obj) : Obj := let r := calcCallees o; match o.allCallees with | some (_ :: _) => o | _ => { r with allCallees := r.allCallees.map fun d => d.filter fun p => !p.2.isEmpty }
theorem callees_get {f} (h : CalleesLaw f) (o : Obj) (h1 : o.allCallees = none) (h2 : o.stats.keys.Nodup) (h3 : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) (g k : Func) :
    (((f o).allCallees.getD []).get g).bind (·.get k) = (o.stats.get k).bind (·.callers.get g) ∧ (g ∈ ((f o).allCallees.getD []).keys ↔ g ∈ o.stats.keys ∨ ∃ p ∈ o.stats, g ∈ p.2.callers.keys) := by
  obtain ⟨d, h4, h5, h6⟩ := (h o).2 (.inl h1) h2 h3
  rw [h4]; exact ⟨h6 g k, h5 g⟩
theorem wL1_no : ¬CalleesLaw wL1 := fun h => absurd (callees_get h o1 rfl (by decide) (by decide) fa fb).1 (by decide)
theorem wL2_no : ¬CalleesLaw wL2 := fun h => absurd ((h { allCallees := some [(fa, [])] }).1 _ _ rfl) (by decide)
theorem wL3_no : ¬CalleesLaw wL3 := fun h => absurd ((callees_get h o1 rfl (by decide) (by decide) fc fb).2.2 (.inl (by decide))) (by decide)

/-! ### Sorting -/

def wCmp1 : {α : Type} → (α → α → Bool) → List (Nat × Int) → (Nat → α) → (Nat → α) → Int := fun lt sel a b => compare lt (sel.map fun p => (p.1, 1)) a b
def wCmp2 : {α : Type} → (α → α → Bool) → List (Nat × Int) → (Nat → α) → (Nat → α) → Int := fun lt sel a b => compare lt sel.reverse a b
def wCmp3 : {α : Type} → (α → α → Bool) → List (Nat × Int) → (Nat → α) → (Nat → α) → Int := fun lt sel a b => compare lt (sel.take 1) a b
abbrev ltI (a b : Int) : Bool := decide (a < b)
theorem wCmp1_no : ¬CompareLaw @wCmp1 := fun h => absurd (((h Int ltI [(0, -1)] (fun _ => 1) (fun _ => 2)).2 [] 0 (-1) [] rfl (by simp)).1 (by decide)) (by decide)
theorem wCmp2_no : ¬CompareLaw @wCmp2 := fun h =>
  absurd (((h Int ltI [(0, 1), (1, 1)] (fun i => i) (fun i => 1 - i)).2 [] 0 1 [(1, 1)] rfl (by simp)).1 (by decide)) (by decide)
theorem wCmp3_no : ¬CompareLaw @wCmp3 := fun h =>
  absurd (((h Int ltI [(0, 1), (1, 1)] (fun i => i) (fun i => 2 * i)).2 [(0, 1)] 1 1 [] rfl (by decide)).1 (by decide)) (by decide)
/-- Only the words themselves -/
def wD1 (t : Dict Txt SortDef) (o : Obj) : Obj := match o.sortArg with | [] => { o with sortArg := t } | _ => o
/-- An abbreviation of several words stands for the first one. -/
def wD2 (t : Dict Txt SortDef) (o : Obj) : Obj := match o.sortArg with | [] => { o with sortArg := (t.foldl (fun s p => fragments p.1 p.2 p.1.length s) ([], [])).1 } | _ => o
/-- Worked out again each time -/
def wD3 (t : Dict Txt SortDef) (o : Obj) : Obj := sortArgDefs t { o with sortArg := [] }
theorem wD1_no : ¬SortDefsLaw wD1 := fun h => by
  obtain ⟨d, h1, _, _, _, h2, _⟩ := (h {}).2 rfl
  have h1 := congrArg Obj.sortArg h1
  simp only [wD1] at h1; subst h1
  exact absurd (h2 ("call", "calls") (by decide)) (by decide +kernel)
theorem wD2_no : ¬SortDefsLaw wD2 := fun h => by
  obtain ⟨d, h1, _, _, _, _, h2⟩ := (h {}).2 rfl
  have h1 := congrArg Obj.sortArg h1
  simp only [wD2] at h1; subst h1
  exact absurd (h2 (tx "c") (by decide +kernel)) (by decide +kernel)
theorem wD3_no : ¬SortDefsLaw wD3 := fun h => absurd ((h { sortArg := [(tx "x", [], [])] }).1 (by decide)) (by decide +kernel)
/-- The other way round -/
def wO1 (o : Obj) (l : List Field) : Obj × R Unit := let r := sortStats sortDefault o l; (match l with | [] => r.1 | _ => reverseOrder r.1, r.2)
/-- Only the first word -/
def wO2 (o : Obj) (l : List Field) : Obj × R Unit := sortStats sortDefault o (l.take 1)
/-- An unknown word leaves the object as it was. -/
def wO3 (o : Obj) (l : List Field) : Obj × R Unit := match sortStats sortDefault o l with | (_, .error e) => (o, .error e) | r => r
/-- 2 stands for the time. -/
def wO4 (o : Obj) (l : List Field) : Obj × R Unit := match l with | [.int b 2] => sortStats sortDefault o [.int b 1] | l => sortStats sortDefault o l
def o2 : Obj := { stats := [(fa, en 1 5 []), (fc, en 2 3 [])] }
theorem real_int (o : Obj) (h : ∀ p ∈ o.stats, p.2.tt.isNaN = false ∧ p.2.ct.isNaN = false) : ∀ p ∈ o.stats, Real p.2 := h
theorem sorted_first {sel st r} (h : Sorted sel st r) (p q : Func × Entry) (hs : st.keys.Nodup) (hp : p ∈ st) (hq : q ∈ st) (hc : 0 < compare Cell.lt sel (cell p) (cell q)) : ∃ x y z, r = x ++ q.1 :: y ++ p.1 :: z := by
  obtain ⟨l, rfl, h1, h2, _⟩ := h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (h1.symm.subset hp)
  have hq := h1.symm.subset hq
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq
    exact ⟨c.map (·.1), d.map (·.1), b.map (·.1), by simp⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · have : ∀ sel, compare Cell.lt sel (cell q) (cell q) = 0 := by
        intro sel; induction sel with
        | nil => rfl
        | cons s sel ih =>
          obtain ⟨i, d⟩ := s; unfold compare
          rcases h : (cell q i).lt (cell q i) with _ | _
          · simp [ih]
          · exfalso
            unfold cell at h; split at h <;> simp only [Cell.lt] at h
            all_goals first
              | (have := ltTxt_asymm _ _ h; rw [h] at this; cases this)
              | (simp only [Num.lt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
                 rcases h.2 with h | ⟨_, h⟩
                 · omega
                 · exact absurd h Rat.lt_irrefl)
      rw [this] at hc; omega
    · have := (List.pairwise_append.1 h2).2.1
      have := (List.pairwise_cons.1 this).1 _ hq
      omega
theorem two {α : Type} {r : List α} {a b : α} (h : ∃ x y z, r = x ++ a :: y ++ b :: z) (hl : r.length = 2) : r = [a, b] := by
  obtain ⟨x, y, z, rfl⟩ := h
  simp only [List.length_append, List.length_cons] at hl
  have h1 : x = [] := List.length_eq_zero_iff.1 (by omega)
  have h2 : y = [] := List.length_eq_zero_iff.1 (by omega)
  have h3 : z = [] := List.length_eq_zero_iff.1 (by omega)
  subst h1 h2 h3; rfl
theorem sorted_o2 {r} (h2 : Sorted [(1, -1)] o2.stats r) : r = [fc, fa] :=
  two (sorted_first h2 (fa, en 1 5 []) (fc, en 2 3 []) (by decide) (by decide) (by decide) (by decide +kernel)) (by obtain ⟨l, rfl, h, _⟩ := h2; rw [List.length_map, h.length_eq]; rfl)
theorem wO1_no : ¬SortLaw wO1 := fun h => by
  have key := fun {f} (h : SortLaw f) => h.sorts o2 (.text (tx "calls")) [] [.text (tx "calls")] [([(1, -1)], tx "call count")] (by decide +kernel) (.inr ⟨by simp, by simp, rfl⟩) (by unfold Known; decide +kernel) (by unfold Dirs; decide) (by unfold Real; decide)
  obtain ⟨r, h1, h2⟩ := key h
  obtain ⟨r', g1, g2⟩ := key sort_law
  rw [sorted_o2 h2] at h1; rw [sorted_o2 g2] at g1
  unfold wO1 at h1; dsimp only at h1; rw [g1] at h1
  have := congrArg (fun x => x.1.fcnList) h1
  revert this; decide
theorem wO2_no : ¬SortLaw wO2 := fun h => by
  obtain ⟨r, h1, _⟩ := h.sorts o2 (.text (tx "calls")) [.text (tx "name")] [.text (tx "calls"), .text (tx "name")] [([(1, -1)], tx "call count"), ([(6, 1)], tx "function name")] (by decide +kernel) (.inr ⟨by simp, by simp [Field.ty], rfl⟩)
    (by unfold Known; decide +kernel) (by unfold Dirs; decide) (by unfold Real; decide)
  have e : (wO2 o2 [.text (tx "calls"), .text (tx "name")]).1.sortType = some (tx "call count") := by decide +kernel
  rw [h1] at e; dsimp only at e; revert e; decide
theorem wO3_no : ¬SortLaw wO3 := fun h => by
  have := h.unknown o2 (.text (tx "x")) [] [.text (tx "x")] [] (.text (tx "x")) [] [] (.inr ⟨by simp, by simp, rfl⟩) rfl (by unfold Known; decide +kernel) (by decide +kernel)
  have := congrArg (fun x => x.1.sortType) this
  revert this; decide +kernel
theorem wO4_no : ¬SortLaw wO4 := fun h => by
  obtain ⟨r, h1, _⟩ := h.sorts o2 (.int false 2) [] [.text (tx "cumulative")] [([(3, -1)], tx "cumulative time")] (by decide +kernel) (.inl ⟨false, 2, "cumulative", rfl, rfl, by decide, rfl⟩) (by unfold Known; decide +kernel) (by unfold Dirs; decide)
    (by unfold Real; decide)
  have e : (wO4 o2 [.int false 2]).1.sortType = some (tx "internal time") := by decide +kernel
  rw [h1] at e; dsimp only at e; revert e; decide

/-- Any object that is no word is a KeyError with it, a list too. -/
def wO5 (o : Obj) (l : List Field) : Obj × R Unit := sortStats sortDefault o (l.map fun a => match a with | .other t i _ => .other t i none | a => a)
/-- With a line of too many digits the table is taken as it is. -/
def wO6 (o : Obj) (l : List Field) : Obj × R Unit := match sortStats sortDefault o l with | (r, .error e) => if e = tooLong then ({ r with fcnList := .list o.stats.keys }, .ok ()) else (r, .error e) | r => r
def noHash : Exc := .typeError (tx "cannot use 'list' as a dict key (unhashable type: 'list')")
theorem wO5_no : ¬SortLaw wO5 := fun h => by
  have := h.unknown o2 (.other 0 0 (some noHash)) [] [.other 0 0 (some noHash)] [] (.other 0 0 (some noHash)) [] [] (.inr ⟨by simp, by simp, rfl⟩) rfl (by unfold Known; decide +kernel) (by decide +kernel)
  have := congrArg (·.2) this
  revert this; decide +kernel
theorem wO6_no : ¬SortLaw wO6 := fun h => by
  have := h.long oh (.text (tx "calls")) [] [.text (tx "calls")] [([(1, -1)], tx "call count")] ⟨_, List.mem_singleton.2 rfl, long_huge⟩ (.inr ⟨by simp, by simp, rfl⟩) (by unfold Known; decide +kernel)
  have := congrArg (·.2) this
  revert this; decide +kernel

/-! ### Selection and the profile -/

def X0 : Outside := ⟨fun t => if t = tx "(" then .ok none else if t = tx "a{99}" then .error (.raised (tx "OverflowError") (tx "the repetition number is too large")) else .ok (some fun s => decide (t = s)), fun _ => tx "?"⟩
/-- The law of `eval_print_amount` has one solution. -/
theorem amount_one {f} (h : AmountLaw f) (W s) (l : List Func) (m) (hl : l.length < 2 ^ 53) : f W s l m = evalPrintAmount W s l m := by
  obtain ⟨q, h1, h2⟩ := h W s l m hl
  obtain ⟨q', g1, g2⟩ := amount_law W s l m hl
  obtain rfl := reduce_fun h1 g1
  rw [h2, g2]
/-- 1.0 is taken as a fraction. -/
def wE1 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := match s with | .float x => evalPrintAmount W (if x = F64.one then .float (F64.zero false) else s) l m | _ => evalPrintAmount W s l m
/-- Cut off in place of rounded -/
def wE2 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := match s with
  | .float x => evalPrintAmount W (if F64.le (F64.zero false) x && F64.lt x F64.one then .int false (F64.mul (F64.ofInt l.length) x).truncInt else s) l m | _ => evalPrintAmount W s l m
/-- A bad pattern leaves nothing. -/
def wE3 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := match s with | .text t => (match W.search t with | .ok none => (evalPrintAmount W s l m).map fun r => ([], r.2) | _ => evalPrintAmount W s l m) | _ => evalPrintAmount W s l m
/-- The last ones in place of the first ones -/
def wE4 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := (evalPrintAmount W s l.reverse m).map fun r => (r.1.reverse, r.2)
/-- Any exception of `re.compile` counts as a bad pattern. -/
def wE5 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := evalPrintAmount { W with search := fun t => match W.search t with | .error _ => .ok none | r => r } s l m
/-- A pattern is not asked about a function whose line has too many digits. -/
def wE6 (W : Outside) (s : Sel) (l : List Func) (m : Txt) : R (List Func × Txt) := match s with | .text _ => evalPrintAmount W s (l.filter fun f => decide ¬Long f.line) m | _ => evalPrintAmount W s l m
theorem wE1_no : ¬AmountLaw wE1 := fun h => absurd (amount_one h X0 (.float F64.one) [fa] [] (by decide)) (by decide +kernel)
theorem wE2_no : ¬AmountLaw wE2 := fun h => absurd (amount_one h X0 (.float (F64.ofRat (3 / 4))) [fa, fb] [] (by decide)) (by decide +kernel)
theorem wE3_no : ¬AmountLaw wE3 := fun h => absurd (amount_one h X0 (.text (tx "(")) [fa] [] (by decide)) (by decide +kernel)
theorem wE4_no : ¬AmountLaw wE4 := fun h => absurd (amount_one h X0 (.int false 1) [fa, fb] [] (by decide)) (by decide +kernel)
theorem wE5_no : ¬AmountLaw wE5 := fun h => absurd (amount_one h X0 (.text (tx "a{99}")) [fa] [] (by decide)) (by decide +kernel)
theorem wE6_no : ¬AmountLaw wE6 := fun h => absurd (amount_one h X0 (.text (tx "x")) [fh] [] (by decide)) (by decide +kernel)
/-- An entry with small counts and int times gives a row. -/
theorem fine {o : Obj} {k : Func} (e : Entry) (he : o.stats.get k = some e) (h1 : ¬Long e.nc) (h2 : ¬Long e.cc) (h3 : e.tt.isFloat = false) (h4 : e.ct.isFloat = false) : ∀ x, ¬RowFails o k x := by
  intro x h
  cases h with
  | missing h => exact h (get_some_mem he)
  | long e' h h' => rw [he] at h; cases h; exact h'.elim h1 h2
  | quotient e' h _ _ h' => rw [he] at h; cases h; rcases h' with ⟨a, _⟩ | ⟨a, _⟩ <;> simp_all
/-- Of several functions with the same name the first one counts. -/
def wP1 (o : Obj) : R StatsProfile := getStatsProfile { o with fcnList := .list (listed o).reverse }
/-- `nc/cc` turned round -/
def wP2 (o : Obj) : R StatsProfile := getStatsProfile { o with stats := o.stats.map fun p => (p.1, { p.2 with cc := p.2.nc, nc := p.2.cc }) }
/-- A function that is missing is passed over. -/
def wP3 (o : Obj) : R StatsProfile := getStatsProfile { o with fcnList := .list ((listed o).filter fun f => decide (f ∈ o.stats.keys)) }
theorem wP1_no : ¬ProfileLaw wP1 := fun h => by
  obtain ⟨t, d, h1, _, h3, h4⟩ := (h { stats := [(fa, en 1 1 []), (fb, en 2 1 [])] } [fa, fb] (.inr ⟨by simp, rfl⟩)).2.2 (by simp) (by intro g hg; rcases List.mem_cons.1 hg with rfl | hg; exact fine (en 1 1 []) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl; obtain rfl := List.mem_singleton.1 hg; exact fine (en 2 1 []) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl)
  obtain ⟨e, p, a1, a2, a3⟩ := h4 [fa] fb [] rfl (by simp)
  have a4 := a3.2.2.2.2.2.2.1
  have : (okOf (wP1 { stats := [(fa, en 1 1 []), (fb, en 2 1 [])] })).map (fun s => (s.funcProfiles.get fb.name).map (·.fileName)) = some (some fa.file) := by decide +kernel
  rw [h1] at this; simp only [okOf, Option.map_some] at this; rw [a2] at this; simp only [Option.map_some, a4] at this
  revert this; decide
theorem wP2_no : ¬ProfileLaw wP2 := fun h => by
  obtain ⟨t, d, h1, _, h3, h4⟩ := (h { stats := [(fa, ⟨1, 2, .i 0, .i 0, []⟩)] } [fa] (.inr ⟨by simp, rfl⟩)).2.2 (by simp) (by intro g hg; obtain rfl := List.mem_singleton.1 hg; exact fine ⟨1, 2, .i 0, .i 0, []⟩ (by decide) (by decide +kernel) (by decide +kernel) rfl rfl)
  obtain ⟨e, p, a1, a2, a3⟩ := h4 [] fa [] rfl (by simp)
  have he : e = ⟨1, 2, .i 0, .i 0, []⟩ := by have : some (⟨1, 2, .i 0, .i 0, []⟩ : Entry) = some e := by rw [← a1]; decide
                                             cases this; rfl
  subst he
  have a4 := a3.2.1 (by decide)
  have : (okOf (wP2 { stats := [(fa, ⟨1, 2, .i 0, .i 0, []⟩)] })).map (fun s => (s.funcProfiles.get fa.name).map (·.ncalls)) = some (some (tx "1/2")) := by decide +kernel
  rw [h1] at this; simp only [okOf, Option.map_some] at this; rw [a2] at this; simp only [Option.map_some, a4] at this
  revert this; decide
theorem wP3_no : ¬ProfileLaw wP3 := fun h => absurd ((h { fcnList := .list [fa] } [fa] (.inl ⟨fa, [], rfl, rfl⟩)).2.1 [] fa [] _ rfl (by simp) (.missing (by decide))) (by decide +kernel)
/-- A count of too many digits gives a profile without functions. -/
def wP4 (o : Obj) : R StatsProfile := match getStatsProfile o with | .error e => if e = tooLong then .ok ⟨o.totalTt, []⟩ else .error e | r => r
/-- A time that cannot be divided gives a profile without functions. -/
def wP5 (o : Obj) : R StatsProfile := match getStatsProfile o with | .error e => if e = noFloat then .ok ⟨o.totalTt, []⟩ else .error e | r => r
theorem wP4_no : ¬ProfileLaw wP4 := fun h => absurd ((h { stats := [(fa, en huge 1 [])] } [fa] (.inr ⟨by simp, rfl⟩)).2.1 [] fa [] _ rfl (by simp) (.long _ rfl (.inl long_huge))) (by decide +kernel)
theorem wP5_no : ¬ProfileLaw wP5 := fun h => absurd ((h { stats := [(fa, ⟨2 ^ 1024, 2 ^ 1024, .f F64.one, .i 0, []⟩)] } [fa] (.inr ⟨by simp, rfl⟩)).2.1 [] fa [] _ rfl (by simp)
  (.quotient _ rfl (by decide +kernel) (by decide +kernel) (.inl ⟨rfl, by show overflowLimit ≤ _; decide +kernel⟩))) (by decide +kernel)
end PyLean.CoreLibs.PstatsMod
