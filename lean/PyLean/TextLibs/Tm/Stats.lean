import PyLean.TextLibs.Tm.Base

/-! Lib/tracemalloc.py:13-176: _format_size, Statistic, StatisticDiff, _compare_grouped_stats and Frame, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-! ### _format_size (:13-27) -/
/-- `abs(size) < n` -/
def below (n : Nat) : Num → Bool | .int i => decide (i.natAbs < n) | .flt x => F64.lt x.abs (F64.ofInt n)
def tooBigX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")
/-- `'%.1f'` or `'%.0f'` of a number: an int is made a float first. -/
def textN (plus one : Bool) : Num → M T | .int i => if (F64.ofInt i).isInf = true then raise tooBigX else return fltT plus one (F64.ofInt i) | .flt x => return fltT plus one x
def TextN {β : Type} (plus one : Bool) (z : Num) (s : S) (y : R β) (K : T → Prop) : Prop := match z with
  | .int i => ((F64.ofInt i).isInf = true → y = (.error tooBigX, s)) ∧ (¬(F64.ofInt i).isInf = true → ∀ t, FltT plus one (F64.ofInt i) t → K t)
  | .flt x => ∀ t, FltT plus one x t → K t
theorem textN_iff {β : Type} {p o z w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : TextN p o z s y K ↔ y = Then (textN p o z w s) k := by
  cases z with
  | int i => unfold TextN textN; dsimp only; rw [one_iff fun _ => fltT_iff, ite_run, then_ite]; exact if_iff Iff.rfl (h _)
  | flt x => unfold TextN textN; dsimp only; rw [one_iff fun _ => fltT_iff]; exact h _
/-- `size / 1024` -/
def lessM {α : Type} (z : Num) (k : Num → M α) : M α := match z with | .int i => quotM i 1024 fun x => k (.flt x) | .flt x => k (.flt (F64.div x (F64.ofInt 1024)))
def unitsS : List String := ["B", "KiB", "MiB", "GiB", "TiB"]
def sized (sign : V) : List String → Num → M V
  | [], _ => return .none
  | u :: l, z =>
    if below 100 z = true ∧ u ≠ "B" then do let b ← truthM sign; let t ← textN b true z; return .str (t ++ 32 :: cs u)
    else if below 10240 z = true ∨ u = "TiB" then do let b ← truthM sign; let t ← textN b false z; return .str (t ++ 32 :: cs u)
    else lessM z fun z => sized sign l z
def Sized (sign : V) (w : World) (s : S) (y : R V) : List String → Num → Prop
  | [], _ => y = (.ok .none, s)
  | u :: l, z => (below 100 z = true ∧ u ≠ "B" → Truth sign w s y fun b s => TextN b true z s y fun t => y = (.ok (.str (t ++ cs " " ++ cs u)), s)) ∧ (¬(below 100 z = true ∧ u ≠ "B") →
    (below 10240 z = true ∨ u = "TiB" → Truth sign w s y fun b s => TextN b false z s y fun t => y = (.ok (.str (t ++ cs " " ++ cs u)), s)) ∧ (¬(below 10240 z = true ∨ u = "TiB") →
      (∀ i, z = .int i → ((quot i 1024).isInf = true → y = (.error bigX, s)) ∧ (¬(quot i 1024).isInf = true → Sized sign w s y l (.flt (quot i 1024)))) ∧ ∀ x, z = .flt x → Sized sign w s y l (.flt (F64.div x (F64.ofInt 1024)))))
theorem sized_iff {sign w s} {y : R V} : ∀ {l z}, Sized sign w s y l z ↔ y = sized sign l z w s
  | [], _ => Iff.rfl
  | u :: l, z => by
    have e : ∀ t : T, t ++ cs " " ++ cs u = t ++ 32 :: cs u := fun t => by simp [cs]
    unfold Sized sized; simp only [ite_run, bind_run, e]
    refine if_iff (truth_iff fun _ _ => textN_iff fun _ => Iff.rfl) (if_iff (truth_iff fun _ _ => textN_iff fun _ => Iff.rfl) ?_)
    cases z with
    | int i =>
      refine Iff.trans ⟨fun l => l.1 i rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩ ?_
      unfold lessM quotM; dsimp only; rw [if_neg (by decide : ¬(1024 : Int) = 0), ite_run]; exact if_iff Iff.rfl sized_iff
    | flt x => exact Iff.trans ⟨fun l => l.2 x rfl, fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact l⟩⟩ sized_iff
/-- The name of the class of a plain value, a tuple or a list -/
def kindName (v : V) : T := if isTuple v = true then cs "tuple" else typeName (inner v)
def absX (v : V) : X := typeX (cs "bad operand type for abs(): '" ++ (kindName v ++ cs "'"))
/-- A size that is None, a text, a tuple or a list has no abs(); another object is out of scope. -/
def formatSize (a : V × V) : M V := match numV a.1 with | some z => sized a.2 unitsS z | none => if plain a.1 = true ∨ (inner a.1).members.isSome = true then raise (absX a.1) else raise badShape
def FormatSizeAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := (∀ z, numV a.1 = some z → Sized a.2 w s y ["B", "KiB", "MiB", "GiB", "TiB"] z) ∧
  (numV a.1 = none → (plain a.1 = true ∨ (inner a.1).members.isSome = true → y = (.error (typeX (cs "bad operand type for abs(): '" ++ (kindName a.1 ++ cs "'"))), s)) ∧ (¬(plain a.1 = true ∨ (inner a.1).members.isSome = true) → y = (.error badShape, s)))
theorem formatSize_iff {a w s y} : FormatSizeAt a w s y ↔ y = formatSize a w s := by
  unfold FormatSizeAt formatSize; cases numV a.1 with
  | some z => exact Iff.trans ⟨fun l => l.1 z rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ sized_iff
  | none => refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_; dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl

/-! ### Statistic (:30-67) -/
/-- `self.a = x` for the names in their order -/
def initA (o : V) (l : List (String × V)) : M V := putAll o l
theorem initA_iff {o l w s y} : PutAll o w y l s ↔ y = initA o l w s := putAll_iff
def statInit (a : V × V × V × V) : M V := initA a.1 [("traceback", a.2.1), ("size", a.2.2.1), ("count", a.2.2.2)]
def StatInitAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := PutAll a.1 w y [("traceback", a.2.1), ("size", a.2.2.1), ("count", a.2.2.2)] s
theorem statInit_iff {a w s y} : StatInitAt a w s y ↔ y = statInit a w s := putAll_iff
/-- The values of the attributes, read one after the other -/
def reads (o : V) : List String → M (List V) | [] => return [] | n :: l => do let v ← readP o n; let r ← reads o l; return v :: r
def Reads {β : Type} (o : V) (w : World) (y : R β) : List String → S → (List V → S → Prop) → Prop | [], s, K => K [] s | n :: l, s, K => ReadP o n w s y fun v s => Reads o w y l s fun r s => K (v :: r) s
theorem reads_iff {β : Type} {o w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (Reads o w y l s K ↔ y = Then (reads o l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold Reads reads; simp only [bind_run, then_then]; exact readP_iff fun _ _ => reads_iff fun _ _ => h _ _
def hashOn (l : List String) (o : V) : M V := do call "hash" [V.list (← reads o l)]
def HashOn (l : List String) (o : V) (w : World) (s : S) (y : R V) : Prop := Reads o w y l s fun v s => y = w.ask "hash" [V.list v] s
theorem hashOn_iff {l o w s y} : HashOn l o w s y ↔ y = hashOn l o w s := by unfold HashOn hashOn; rw [bind_run]; exact reads_iff fun _ _ => Iff.rfl
def statHash (o : V) : M V := hashOn ["traceback", "size", "count"] o
def StatHashAt (o : V) := HashOn ["traceback", "size", "count"] o
def eqOn (c : String) (l : List String) (a : V × V) : M V := ofClass c a.2 (sameBy a.1 a.2 l)
def EqOn (c : String) (l : List String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := OfClass c a.2 w s y fun s => SameBy a.1 a.2 w y l s
theorem eqOn_iff {c l a w s y} : EqOn c l a w s y ↔ y = eqOn c l a w s := ofClass_iff fun _ => sameBy_iff
def statEq (a : V × V) : M V := eqOn "Statistic" ["traceback", "size", "count"] a
def StatEqAt (a : V × V) := EqOn "Statistic" ["traceback", "size", "count"] a
/-- What stands behind the text when self.count is true -/
def average (o : V) (t : T) : M V := do
  if (← truthM (← readP o "count")) = true then do let a ← divM (← readP o "size") (← readP o "count"); let r ← strM (← call "_format_size" [a, .bool false]); return .str (t ++ (cs ", average=" ++ r))
  else return .str t
def Average (o : V) (t : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "count" w s y fun c s => Truth c w s y fun b s => (b = true → ReadP o "size" w s y fun z s => ReadP o "count" w s y fun c s => Div z c w s y fun a s =>
  On (w.ask "_format_size" [a, .bool false] s) y fun r s => Str r w s y fun r s => y = (.ok (.str (t ++ (cs ", average=" ++ r))), s)) ∧ (¬b = true → y = (.ok (.str t), s))
theorem average_iff {o t w s y} : Average o t w s y ↔ y = average o t w s := by
  unfold Average average; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => div_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => Iff.rfl) Iff.rfl
def statStr (a : Kinds × V) : M V := do
  let (k, o) := a
  let tb ← readP o "traceback"; let z ← call "_format_size" [← readP o "size", .bool false]; let c ← readP o "count"
  let tb ← strM tb; let z ← strM z; let c ← pctI k false 3 c
  average o (tb ++ (cs ": size=" ++ (z ++ (cs ", count=" ++ c))))
def StatStrAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "traceback" w s y fun tb s => ReadP a.2 "size" w s y fun z s => On (w.ask "_format_size" [z, .bool false] s) y fun z s => ReadP a.2 "count" w s y fun c s =>
  Str tb w s y fun tb s => Str z w s y fun z s => PctI a.1 false 3 c s y fun c s => Average a.2 (tb ++ (cs ": size=" ++ (z ++ (cs ", count=" ++ c)))) w s y
theorem statStr_iff {a w s y} : StatStrAt a w s y ↔ y = statStr a w s := by
  unfold StatStrAt statStr; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => pctI_iff fun _ _ => average_iff
def statRepr (a : Kinds × V) : M V := do
  let (k, o) := a
  let tb ← readP o "traceback"; let z ← readP o "size"; let c ← readP o "count"
  let tb ← reprM tb; let z ← pctI k false 2 z; let c ← pctI k false 3 c
  return .str (cs "<Statistic traceback=" ++ (tb ++ (cs " size=" ++ (z ++ (cs " count=" ++ (c ++ cs ">"))))))
def StatReprAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "traceback" w s y fun tb s => ReadP a.2 "size" w s y fun z s => ReadP a.2 "count" w s y fun c s =>
  Repr tb w s y fun tb s => PctI a.1 false 2 z s y fun z s => PctI a.1 false 3 c s y fun c s => y = (.ok (.str (cs "<Statistic traceback=" ++ (tb ++ (cs " size=" ++ (z ++ (cs " count=" ++ (c ++ cs ">"))))))), s)
theorem statRepr_iff {a w s y} : StatReprAt a w s y ↔ y = statRepr a w s := by
  unfold StatReprAt statRepr; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => pctI_iff fun _ _ => pctI_iff fun _ _ => Iff.rfl
def statKey (o : V) : M V := do return V.list (← reads o ["size", "count", "traceback"])
def StatKeyAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "size" w s y fun z s => ReadP o "count" w s y fun c s => ReadP o "traceback" w s y fun t s => y = (.ok (V.list [z, c, t]), s)
theorem statKey_iff {o w s y} : StatKeyAt o w s y ↔ y = statKey o w s := by unfold statKey; rw [bind_run]; exact (reads_iff (l := ["size", "count", "traceback"]) (K := fun v s => y = (.ok (V.list v), s)) fun _ _ => Iff.rfl)

/-! ### StatisticDiff (:70-117) -/
structure DiffArgs where
  tb : V
  size : V
  sizeDiff : V
  count : V
  countDiff : V
def diffInit (a : V × DiffArgs) : M V := initA a.1 [("traceback", a.2.tb), ("size", a.2.size), ("size_diff", a.2.sizeDiff), ("count", a.2.count), ("count_diff", a.2.countDiff)]
def DiffInitAt (a : V × DiffArgs) (w : World) (s : S) (y : R V) : Prop := PutAll a.1 w y [("traceback", a.2.tb), ("size", a.2.size), ("size_diff", a.2.sizeDiff), ("count", a.2.count), ("count_diff", a.2.countDiff)] s
theorem diffInit_iff {a w s y} : DiffInitAt a w s y ↔ y = diffInit a w s := putAll_iff
def diffHash (o : V) : M V := hashOn ["traceback", "size", "size_diff", "count", "count_diff"] o
def DiffHashAt (o : V) := HashOn ["traceback", "size", "size_diff", "count", "count_diff"] o
def diffEq (a : V × V) : M V := eqOn "StatisticDiff" ["traceback", "size", "size_diff", "count", "count_diff"] a
def DiffEqAt (a : V × V) := EqOn "StatisticDiff" ["traceback", "size", "size_diff", "count", "count_diff"] a
def diffStr (a : Kinds × V) : M V := do
  let (k, o) := a
  let tb ← readP o "traceback"; let z ← call "_format_size" [← readP o "size", .bool false]; let d ← call "_format_size" [← readP o "size_diff", .bool true]; let c ← readP o "count"; let e ← readP o "count_diff"
  let tb ← strM tb; let z ← strM z; let d ← strM d; let c ← pctI k false 4 c; let e ← pctI k true 5 e
  average o (tb ++ (cs ": size=" ++ (z ++ (cs " (" ++ (d ++ (cs "), count=" ++ (c ++ (cs " (" ++ (e ++ cs ")")))))))))
def DiffStrAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "traceback" w s y fun tb s => ReadP a.2 "size" w s y fun z s => On (w.ask "_format_size" [z, .bool false] s) y fun z s =>
  ReadP a.2 "size_diff" w s y fun d s => On (w.ask "_format_size" [d, .bool true] s) y fun d s => ReadP a.2 "count" w s y fun c s => ReadP a.2 "count_diff" w s y fun e s =>
  Str tb w s y fun tb s => Str z w s y fun z s => Str d w s y fun d s => PctI a.1 false 4 c s y fun c s => PctI a.1 true 5 e s y fun e s => Average a.2 (tb ++ (cs ": size=" ++ (z ++ (cs " (" ++ (d ++ (cs "), count=" ++ (c ++ (cs " (" ++ (e ++ cs ")"))))))))) w s y
theorem diffStr_iff {a w s y} : DiffStrAt a w s y ↔ y = diffStr a w s := by
  unfold DiffStrAt diffStr; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => pctI_iff fun _ _ => pctI_iff fun _ _ => average_iff
def diffRepr (a : Kinds × V) : M V := do
  let (k, o) := a
  let tb ← readP o "traceback"; let z ← readP o "size"; let d ← readP o "size_diff"; let c ← readP o "count"; let e ← readP o "count_diff"
  let tb ← reprM tb; let z ← pctI k false 2 z; let d ← pctI k true 3 d; let c ← pctI k false 4 c; let e ← pctI k true 5 e
  return .str (cs "<StatisticDiff traceback=" ++ (tb ++ (cs " size=" ++ (z ++ (cs " (" ++ (d ++ (cs ") count=" ++ (c ++ (cs " (" ++ (e ++ cs ")>"))))))))))
def DiffReprAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "traceback" w s y fun tb s => ReadP a.2 "size" w s y fun z s => ReadP a.2 "size_diff" w s y fun d s => ReadP a.2 "count" w s y fun c s => ReadP a.2 "count_diff" w s y fun e s =>
  Repr tb w s y fun tb s => PctI a.1 false 2 z s y fun z s => PctI a.1 true 3 d s y fun d s => PctI a.1 false 4 c s y fun c s => PctI a.1 true 5 e s y fun e s =>
  y = (.ok (.str (cs "<StatisticDiff traceback=" ++ (tb ++ (cs " size=" ++ (z ++ (cs " (" ++ (d ++ (cs ") count=" ++ (c ++ (cs " (" ++ (e ++ cs ")>"))))))))))), s)
theorem diffRepr_iff {a w s y} : DiffReprAt a w s y ↔ y = diffRepr a w s := by
  unfold DiffReprAt diffRepr; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => pctI_iff fun _ _ => pctI_iff fun _ _ => pctI_iff fun _ _ => pctI_iff fun _ _ => Iff.rfl
def diffKey (o : V) : M V := do
  let d ← absM (← readP o "size_diff"); let z ← readP o "size"; let e ← absM (← readP o "count_diff"); let c ← readP o "count"; let t ← readP o "traceback"
  return V.list [d, z, e, c, t]
def DiffKeyAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "size_diff" w s y fun d s => Abs' d w s y fun d s => ReadP o "size" w s y fun z s => ReadP o "count_diff" w s y fun e s => Abs' e w s y fun e s =>
  ReadP o "count" w s y fun c s => ReadP o "traceback" w s y fun t s => y = (.ok (V.list [d, z, e, c, t]), s)
theorem diffKey_iff {o w s y} : DiffKeyAt o w s y ↔ y = diffKey o w s := by
  unfold DiffKeyAt diffKey; simp only [bind_run]
  exact readP_iff fun _ _ => abs_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => abs_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl

/-! ### _compare_grouped_stats (:120-137) -/
/-- One group of the new snapshot -/
def newOne (old p : V) : M V := do
  let (tb, stat) ← unpackTwo p
  let prev ← meth old "pop" [tb, .none]
  if prev ≠ .none then do
    let z ← readP stat "size"; let d ← subM (← readP stat "size") (← readP prev "size"); let c ← readP stat "count"; let e ← subM (← readP stat "count") (← readP prev "count")
    call "StatisticDiff" [tb, z, d, c, e]
  else do let z ← readP stat "size"; let d ← readP stat "size"; let c ← readP stat "count"; let e ← readP stat "count"; call "StatisticDiff" [tb, z, d, c, e]
def NewOne {β : Type} (old p : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := UnpackTwo p w s y fun tb stat s => Meth old "pop" [tb, .none] w s y fun prev s =>
  (prev ≠ .none → ReadP stat "size" w s y fun z s => ReadP stat "size" w s y fun a s => ReadP prev "size" w s y fun b s => Sub a b w s y fun d s => ReadP stat "count" w s y fun c s => ReadP stat "count" w s y fun a s => ReadP prev "count" w s y fun b s => Sub a b w s y fun e s =>
    On (w.ask "StatisticDiff" [tb, z, d, c, e] s) y K) ∧
  (¬prev ≠ .none → ReadP stat "size" w s y fun z s => ReadP stat "size" w s y fun d s => ReadP stat "count" w s y fun c s => ReadP stat "count" w s y fun e s => On (w.ask "StatisticDiff" [tb, z, d, c, e] s) y K)
theorem newOne_iff {β : Type} {o p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewOne o p w s y K ↔ y = Then (newOne o p w s) k := by
  unfold NewOne newOne; simp only [bind_run, ite_run, then_then, then_ite]
  exact unpackTwo_iff fun _ _ _ => meth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => sub_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => sub_iff fun _ _ => on_iff h)
    (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff h)
/-- One group that only the old snapshot has -/
def oldOne (p : V) : M V := do
  let (tb, stat) ← unpackTwo p
  let d ← negM (← readP stat "size"); let e ← negM (← readP stat "count"); call "StatisticDiff" [tb, .int 0, d, .int 0, e]
def OldOne {β : Type} (p : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := UnpackTwo p w s y fun tb stat s => ReadP stat "size" w s y fun z s => Neg' z w s y fun d s => ReadP stat "count" w s y fun c s => Neg' c w s y fun e s => On (w.ask "StatisticDiff" [tb, .int 0, d, .int 0, e] s) y K
theorem oldOne_iff {β : Type} {p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OldOne p w s y K ↔ y = Then (oldOne p w s) k := by
  unfold OldOne oldOne; simp only [bind_run, then_then]
  exact unpackTwo_iff fun _ _ _ => readP_iff fun _ _ => neg_iff fun _ _ => readP_iff fun _ _ => neg_iff fun _ _ => on_iff h
/-- `[f(x) for x in l]`, one after the other -/
def eachM {α : Type} (f : V → M α) : List V → M (List α) | [] => return [] | x :: l => do let v ← f x; let r ← eachM f l; return v :: r
def EachAt {α : Type} (F : V → S → (α → S → Prop) → Prop) : List V → S → (List α → S → Prop) → Prop | [], s, K => K [] s | x :: l, s, K => F x s fun v s => EachAt F l s fun r s => K (v :: r) s
theorem each_iff {α β : Type} {F : V → S → (α → S → Prop) → Prop} {f : V → M α} {w : World} {y : R β} (g : ∀ x s K (k : α → S → R β), (∀ v s, K v s ↔ y = k v s) → (F x s K ↔ y = Then (f x w s) k)) :
    ∀ {l s K} {k : List α → S → R β}, (∀ v s, K v s ↔ y = k v s) → (EachAt F l s K ↔ y = Then (eachM f l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold EachAt eachM; simp only [bind_run, then_then]; exact g _ _ _ _ fun _ _ => each_iff g fun _ _ => h _ _
def compareStats (a : V × V) : M V := do
  let r ← newM 0 .nil
  let l ← eachM (newOne a.1) (← iterM (← meth a.2 "items"))
  let m ← eachM oldOne (← iterM (← meth a.1 "items"))
  return refill r (V.list (l ++ m))
def CompareStatsAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.2 "items" [] w s y fun i t => Iter i w t y fun i t => EachAt (fun p s K => NewOne a.1 p w s y K) i t fun l t =>
  Meth a.1 "items" [] w t y fun i t => Iter i w t y fun i t => EachAt (fun p s K => OldOne p w s y K) i t fun m t => y = (.ok (newV s 0 (V.list (l ++ m))), t)
theorem compareStats_iff {a w s y} : CompareStatsAt a w s y ↔ y = compareStats a w s := by
  unfold CompareStatsAt compareStats; simp only [bind_run, newM_run, then_ok]
  exact meth_iff fun _ _ => iter_iff fun _ _ => each_iff (F := fun p s K => NewOne a.1 p w s y K) (f := newOne a.1) (fun _ _ _ _ => newOne_iff) fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => each_iff (F := fun p s K => OldOne p w s y K) (f := oldOne) (fun _ _ _ _ => oldOne_iff) fun _ _ => Iff.rfl

/-! ### Frame (:140-176) -/
/-- `v[n]` for a tuple, a list or a text, or another object that is asked -/
def outOf (v : V) : X := builtinX "IndexError" ["LookupError"] (match v with | .str _ => cs "string index out of range" | v => if isTuple v = true then cs "tuple index out of range" else cs "list index out of range")
def subX (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))
def partsV (v : V) : Option (List V) := match v with | .str t => some (t.map fun c => .str [c]) | v => (inner v).members
def atM (v : V) (n : Nat) : M V := match partsV v with
  | some l => (match l[n]? with | some x => return x | none => raise (outOf v))
  | none => if plain v = true then raise (subX v) else call "[]" [v, .int n]
def AtM {β : Type} (v : V) (n : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, partsV v = some l → (∀ x, l[n]? = some x → K x s) ∧ (l.length ≤ n → y = (.error (outOf v), s))) ∧
  (partsV v = none → (plain v = true → y = (.error (subX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .int n] s) y K))
theorem at_iff {β : Type} {v n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AtM v n w s y K ↔ y = Then (atM v n w s) k := by
  unfold AtM atM; cases partsV v with
  | none => refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    dsimp only; cases e : l[n]? with
    | some x => exact ⟨fun g => (h _ _).1 (g.1 x rfl), fun g => ⟨fun _ q => (by cases q; exact (h _ _).2 g), fun q => by rw [List.getElem?_eq_none q] at e; cases e⟩⟩
    | none => exact ⟨fun g => g.2 (List.getElem?_eq_none_iff.1 e), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
theorem at_last {v n w s} {y : R V} : (AtM v n w s y fun v s => y = (.ok v, s)) ↔ y = atM v n w s := (at_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
/-- `self.a[n]` -/
def fieldAt (a : String) (n : Nat) (o : V) : M V := do atM (← readP o a) n
def FieldAt (a : String) (n : Nat) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o a w s y fun v s => AtM v n w s y fun v s => y = (.ok v, s)
theorem fieldAt_iff {a n o w s y} : FieldAt a n o w s y ↔ y = fieldAt a n o w s := by unfold FieldAt fieldAt; rw [bind_run]; exact readP_iff fun _ _ => at_last
def frameInit (a : V × V) : M V := initA a.1 [("_frame", a.2)]
def FrameInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := PutAll a.1 w y [("_frame", a.2)] s
theorem frameInit_iff {a w s y} : FrameInitAt a w s y ↔ y = frameInit a w s := putAll_iff
def frameFile (o : V) : M V := fieldAt "_frame" 0 o
def FrameFileAt (o : V) := FieldAt "_frame" 0 o
def frameLine (o : V) : M V := fieldAt "_frame" 1 o
def FrameLineAt (o : V) := FieldAt "_frame" 1 o
def frameEq (a : V × V) : M V := eqOn "Frame" ["_frame"] a
def FrameEqAt (a : V × V) := EqOn "Frame" ["_frame"] a
/-- `self.n < other.n` for an other of the class c -/
def ltOn (c n : String) (a : V × V) : M V := ofClass c a.2 do ltM (← readP a.1 n) (← readP a.2 n)
def LtOn (c n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := OfClass c a.2 w s y fun s => ReadP a.1 n w s y fun x s => ReadP a.2 n w s y fun z s => LessAt x z w s y
theorem ltOn_iff {c n a w s y} : LtOn c n a w s y ↔ y = ltOn c n a w s := ofClass_iff fun _ => by simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => less_iff
def frameLt (a : V × V) : M V := ltOn "Frame" "_frame" a
def FrameLtAt (a : V × V) := LtOn "Frame" "_frame" a
/-- `hash(self.n)` -/
def hashAt (n : String) (o : V) : M V := do call "hash" [← readP o n]
def HashAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = w.ask "hash" [v] s
theorem hashAt_iff {n o w s y} : HashAt n o w s y ↔ y = hashAt n o w s := by unfold HashAt hashAt; rw [bind_run]; exact readP_iff fun _ _ => Iff.rfl
def frameHash (o : V) : M V := hashAt "_frame" o
def FrameHashAt (o : V) := HashAt "_frame" o
def frameStr (o : V) : M V := do let f ← strM (← readP o "filename"); let l ← strM (← readP o "lineno"); return .str (f ++ (cs ":" ++ l))
def FrameStrAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "filename" w s y fun f s => Str f w s y fun f s => ReadP o "lineno" w s y fun l s => Str l w s y fun l s => y = (.ok (.str (f ++ (cs ":" ++ l))), s)
theorem frameStr_iff {o w s y} : FrameStrAt o w s y ↔ y = frameStr o w s := by unfold FrameStrAt frameStr; simp only [bind_run]; exact readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def frameRepr (o : V) : M V := do let f ← reprM (← readP o "filename"); let l ← reprM (← readP o "lineno"); return .str (cs "<Frame filename=" ++ (f ++ (cs " lineno=" ++ (l ++ cs ">"))))
def FrameReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "filename" w s y fun f s => Repr f w s y fun f s => ReadP o "lineno" w s y fun l s => Repr l w s y fun l s => y = (.ok (.str (cs "<Frame filename=" ++ (f ++ (cs " lineno=" ++ (l ++ cs ">"))))), s)
theorem frameRepr_iff {o w s y} : FrameReprAt o w s y ↔ y = frameRepr o w s := by unfold FrameReprAt frameRepr; simp only [bind_run]; exact readP_iff fun _ _ => repr_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
