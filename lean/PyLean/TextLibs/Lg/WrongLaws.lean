import PyLean.TextLibs.Lg.Run2
import PyLean.TextLibs.Lg.Locks
import PyLean.TextLibs.Lg.SmallLaws
import PyLean.TextLibs.Lg.WrongDefs
import PyLean.TextLibs.Lg.LoggerSpec

/-! What the laws of Lib/logging/__init__.py exclude. Each law is stated here for any function in the place of the one that it is about, holds for that one, and is refuted for wrong ones. -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

/-- `Logger._log` that lets the ValueError for another number of items go on -/
theorem lgLogger__log_wrong5 : Refuted (logLow_only lW) (logStrict lW) :=
  bad (logLow_only lW), (ob 5, ⟨ob 1, ob 3, ob 3, none, none, none, none⟩), { tape := [ok (ob 3), yes, ok (tupV [ob 1, ob 2, ob 3])] }

/-! ### The tree and the cache -/

/-- The acts with `get` for getLogger and `level` for setLevel -/
def actBy (get : C → T → C) (level : C → Ref → Int → C) (c : C) : Act → C
  | .get t => get c t
  | .level r l => if Has c r then level c r l else c
  | a => act c a
def setLev (c : C) (r : Ref) (l : Int) : C := clr { c with lev := upd c.lev r l }
theorem actBy_right : actBy getP setLev = act := by funext c a; cases a <;> rfl
def TreeLawOf (get : C → T → C) : Prop := ∀ l : List Act, GoodActs l → ∀ t, (l.foldl (actBy get setLev) {}).D t = .log →
  ∃ p : Ref, (l.foldl (actBy get setLev) {}).par t = some p ∧ (∀ v, p = some v ↔ Above v t ∧ (l.foldl (actBy get setLev) {}).D v = .log ∧ ∀ w, Above w t → (l.foldl (actBy get setLev) {}).D w = .log → w.length ≤ v.length)
theorem treeLawOf_right : TreeLawOf getP := by unfold TreeLawOf; rw [actBy_right]; exact treeLaw_good
/-- A new logger that does not become the parent of those below it that are there -/
def getNoKids (c : C) (t : T) : C := match c.D t with | .log => c | _ => parents (fresh c t) t
/-- A new logger that becomes the parent of all below it, also of those that have a nearer one -/
def getAllKids (c : C) (t : T) : C := match c.D t with
  | .log => c
  | .no => parents (fresh c t) t
  | .ph l => let d := fresh c t; parents { d with par := l.foldl (fun p k => upd p k (some (some t))) d.par } t
theorem good_of {t : T} (h : ∀ i, i < t.length → t[i]? = some 46 → t[i + 1]? ≠ some 46) (h' : ¬t <+: cs "root") : Good t := ⟨fun i e => h i (List.getElem?_eq_some_iff.1 e).1 e, h'⟩
def abActs : List Act := [.get (cs "a.b.c"), .get (cs "a.b"), .get (cs "a")]
theorem abActs_good : GoodActs abActs := fun t ht => by
  simp only [abActs, List.mem_cons, Act.get.injEq, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact good_of (by decide) (by decide)
theorem lgTree_wrong1 : ¬TreeLawOf getNoKids := fun h => by
  obtain ⟨p, a, b⟩ := h abActs abActs_good (cs "a.b") (by decide)
  have e : (abActs.foldl (actBy getNoKids setLev) {}).par (cs "a.b") = some none := by decide
  rw [e] at a; cases a
  have := (b (cs "a")).2 ⟨⟨by decide, cs "b", rfl⟩, by decide, fun w ⟨_, r, hw⟩ _ => by
    have : w.length ≤ 2 := by have := congrArg List.length hw; simp [cs] at this; omega
    rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
    · exact Nat.zero_le _
    · exact Nat.le_refl _
    · simp only [cs, List.cons_append] at hw; replace hw := congrArg (List.drop 2) hw; rcases w with _ | ⟨z, w⟩ <;> simp at hw⟩
  cases this
theorem lgTree_wrong2 : ¬TreeLawOf getAllKids := fun h => by
  obtain ⟨p, a, b⟩ := h abActs abActs_good (cs "a.b.c") (by decide)
  have e : (abActs.foldl (actBy getAllKids setLev) {}).par (cs "a.b.c") = some (some (cs "a")) := by decide
  rw [e] at a; cases a
  have := ((b (cs "a")).1 rfl).2.2 (cs "a.b") ⟨by decide, cs "c", rfl⟩ (by decide)
  revert this; decide

def CacheLawOf (level : C → Ref → Int → C) : Prop := ∀ l : List Act, GoodActs l → ∀ r, Has (l.foldl (actBy getP level) {}) r → ∀ n, (asked (l.foldl (actBy getP level) {}) r n).1 = plainAns (l.foldl (actBy getP level) {}) r n
theorem cacheLawOf_right : CacheLawOf setLev := by unfold CacheLawOf; rw [actBy_right]; exact cacheLaw_good.1
/-- setLevel that empties no cache; one that empties only the cache of the logger itself -/
def levKeep (c : C) (r : Ref) (l : Int) : C := { c with lev := upd c.lev r l }
def levOwn (c : C) (r : Ref) (l : Int) : C := { c with lev := upd c.lev r l, cache := upd c.cache r fun _ => none }
def levActs : List Act := [.get (cs "a"), .query (some (cs "a")) 20, .level none 10]
theorem levActs_good : GoodActs levActs := fun t ht => by
  simp only [levActs, List.mem_cons, Act.get.injEq, List.not_mem_nil, or_false, reduceCtorEq] at ht; subst ht; exact good_of (by decide) (by decide)
theorem lgCache_wrong1 : ¬CacheLawOf levKeep := fun h => absurd (h levActs levActs_good (some (cs "a")) (fun t e => by cases e; decide) 20) (by decide +kernel)
theorem lgCache_wrong2 : ¬CacheLawOf levOwn := fun h => absurd (h levActs levActs_good (some (cs "a")) (fun t e => by cases e; decide) 20) (by decide +kernel)

/-! ### The bodies run in the outside of loggers -/

/-- Lg.EnabledLaw with `en` in the place of the body of isEnabledFor -/
def EnabledLawOf (en : World (C × Its) Ob → Ob × Ob → LM Ob) : Prop := ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ m : Int, ∃ N, ∀ n, N ≤ n → ∀ i, ∃ i', bodies n l ({}, i) = (.ok (), (acts l {}, i')) ∧
  (en (lev2 n) (.log r, .int m) (acts l {}, i')).1 = .ok (.bool (!(acts l {}).dis r && (decide ((acts l {}).off < m) && decide (eff (acts l {}) r ≤ m))))
theorem enabledLawOf_right : EnabledLawOf isEnabledFor := fun l hg r hr m => by
  obtain ⟨N, h⟩ := enabledLaw_proven l hg r hr m
  exact ⟨N, fun n hn i => by obtain ⟨i', _, a, b, _⟩ := h n hn i; exact ⟨i', a, b⟩⟩
theorem lgEnabled_wrong1 : ¬EnabledLawOf enabledNoManager := fun h => by
  obtain ⟨N, h⟩ := h [.off 50] (fun t ht => by simp at ht) none (fun _ e => by cases e) 40
  obtain ⟨i', _, b⟩ := h (N + 2) (by omega) (fun _ => [], 0)
  have e : (enabledNoManager (lev2 (N + 2)) (.log none, .int 40) (acts [.off 50] {}, i')).1 = .ok (.bool true) := rfl
  rw [e] at b; revert b; simp; decide
/-- isEnabledFor for a level that is over that of the logger, not at it -/
def enabledOver {U O : Type} (W : World U O) : O × O → M U O O := fun (self, level) => do
  let e ← W.call "_.getEffectiveLevel()" [self]
  return W.bool ((← W.test "_ >= _" [level, e]) && !(← W.test "_ >= _" [e, level]))
theorem lgEnabled_wrong2 : ¬EnabledLawOf enabledOver := fun h => by
  obtain ⟨N, h⟩ := h [] (fun t ht => by simp at ht) none (fun _ e => by cases e) 30
  obtain ⟨i', _, b⟩ := h (N + 2) (by omega) (fun _ => [], 0)
  have e : (enabledOver (lev2 (N + 2)) (.log none, .int 30) (acts [] {}, i')).1 = .ok (.bool false) := rfl
  rw [e] at b; revert b; simp; decide

def ReachLawOf (call : World (C × Its) Ob → Nat → Ob × Ob → LM Unit) : Prop := ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ (prop : Ref → Bool) (hs : Ref → List Nat) (hlev : Nat → Int) (rlev : Int) (last : Option Nat) (B : Nat), (∀ r, (hs r).length ≤ B) →
  let c : C := { acts l {} with prop, hs, hlev, rlev, last }
  ∃ N, ∀ n, N ≤ n → ∀ i, ∃ i', call (lev2 n) n (.log r, .rcd) (c, i) = (.ok (), (give c (reach c (chain c.D r)), i'))
theorem reachLawOf_right : ReachLawOf callHandlers := reachLaw_proven
/-- `lastResort` also gets a record that all handlers refused for its level. -/
theorem lgReach_wrong1 : ¬ReachLawOf callCounted := fun h => by
  obtain ⟨N, h⟩ := h [] (fun t ht => by simp at ht) none (fun _ e => by cases e) (fun _ => true) (fun _ => [1]) (fun k => if k = 1 then 50 else 0) 30 (some 0) 1 (fun _ => Nat.le_refl _)
  obtain ⟨i', e⟩ := h (N + 3) (by omega) (fun _ => [], 0)
  have := congrArg (fun x => x.2.1.got) e
  exact absurd (Eq.trans (show [0] = _ from rfl) (Eq.trans this (show _ = [] from rfl))) (by decide)
/-- callHandlers that goes on over a logger that does not propagate -/
def callAll {U O : Type} (W : World U O) (n : Nat) : O × O → M U O Unit := fun (self, r) => do
  let _ ← whileX W (fun (x : O × Int) => do
    if (← W.truth x.1) = false then return .inr x.2 else return .inl (← W.attr "parent" x.1, ← ownHandlers W n r x.1 x.2)) n (self, 0)
theorem lgReach_wrong2 : ¬ReachLawOf callAll := fun h => by
  obtain ⟨N, h⟩ := h [.get (cs "a")] (fun t ht => by simp at ht; subst ht; exact good_of (by decide) (by decide)) (some (cs "a")) (fun t e => by cases e; decide) (fun _ => false) (fun _ => [1]) (fun _ => 0) 30 none 1 (fun _ => Nat.le_refl _)
  obtain ⟨i', e⟩ := h (N + 4) (by omega) (fun _ => [], 0)
  have := congrArg (fun x => x.2.1.got) e
  exact absurd (Eq.trans (show [1, 1] = _ from rfl) (Eq.trans this (show _ = [1] from rfl))) (by decide)

/-! ### Locks: the conjuncts of LockLaw for Handler.handle and _prepareFork, and one for FileHandler.close -/

theorem lgLocks_wrong1 : ¬∀ {U O : Type} (W : World U O) a, Bal (handleLeak (cnt W) a) := fun h => absurd (h lW (ob 0, ob 1) ({ tape := [ok (ob 2), no, yes, ok (ob 3), ok (ob 3), { raise := some (errV "OSError" 0) }] }, 0)) (by decide +kernel)
theorem lgLocks_wrong2 : ¬∀ {U O : Type} (W : World U O) (s : U × Int), (prepareGive (cnt W) () s).2.2 = s.2 + (match (prepareGive (cnt W) () s).1 with | .ok _ => 1 | .error _ => 0) := fun h => absurd (h lW ({}, 0)) (by decide +kernel)
theorem lgLocks_wrong3 : ¬∀ {U O : Type} (W : World U O) (s : U × Int), (prepareKeep (cnt W) () s).2.2 = s.2 + (match (prepareKeep (cnt W) () s).1 with | .ok _ => 1 | .error _ => 0) :=
  fun h => absurd (h lW ({ tape := [{ raise := some (errV "OSError" 0) }] }, 0)) (by decide +kernel)
/-- FileHandler.close that gives the lock back only after a success -/
def fileCloseLeak {U O : Type} (W : World U O) : O → M U O Unit := fun self => do
  let l ← W.attr "lock" self
  do_ W "_.__enter__()" [l]
  finallyX (dropStream W self) (do_ W "StreamHandler.close(_)" [self])
  do_ W "_.__exit__()" [l]
theorem lgLocks_wrong4 : ¬∀ {U O : Type} (W : World U O) a, Bal (fileCloseLeak (cnt W) a) := fun h => absurd (h lW (ob 0) ({ tape := [ok (ob 1), ok (ob 1), ok (ob 2), yes, { raise := some (errV "OSError" 0) }] }, 0)) (by decide +kernel)

/-! ### Filters, names of levels and `validate` -/

def SubtreeLawOf (g : World Unit V → V × V → M Unit V V) : Prop := ∀ (f r : T) (s : Unit), ∃ b : Bool, g (nW f r) (ob 0, ob 1) s = (.ok (.at 1 [if b then 1 else 0]), s) ∧ (b = true ↔ f = [] ∨ r = f ∨ ∃ q, r = f ++ 46 :: q)
theorem subtreeLawOf_right : SubtreeLawOf nameFilter := subtreeLaw_proven
/-- `ab` is not below `a`. -/
theorem lgSubtree_wrong1 : ¬SubtreeLawOf filterPrefix := fun h => by
  obtain ⟨b, a, i⟩ := h (cs "a") (cs "ab") ()
  have e : filterPrefix (nW (cs "a") (cs "ab")) (ob 0, ob 1) () = (.ok (.at 1 [1]), ()) := by decide +kernel
  rw [e] at a; cases b
  · revert a; decide
  · rcases i.1 rfl with h | h | ⟨q, h⟩
    · revert h; decide
    · revert h; decide
    · simp [cs] at h
/-- A filter that lets only the logger itself through -/
def filterSame {U O : Type} (W : World U O) : O × O → M U O O := fun (self, r) => do W.call "_ == _" [← W.attr "name" self, ← W.attr "name" r]
theorem lgSubtree_wrong2 : ¬SubtreeLawOf filterSame := fun h => by
  obtain ⟨b, a, i⟩ := h (cs "a") (cs "a.b") ()
  have e : filterSame (nW (cs "a") (cs "a.b")) (ob 0, ob 1) () = (.ok (.at 1 [0]), ()) := by decide +kernel
  rw [e, i.2 (.inr (.inr ⟨cs "b", rfl⟩))] at a; revert a; decide

def LastRecordLawOf (g : World (List V) V → Nat → V × V → M (List V) V V) : Prop := ∀ (A : Nat → Nat → Says) (has : Nat → Bool) (l : List Nat) (r n : Nat), l.length < n →
  (g (fW A has) n (ob 0, .at 21 [r]) (l.map fun k => .at 20 [k])).1 = .ok (match through A l r with | some r => .at 21 [r] | none => .at 1 [0])
theorem lastRecordLawOf_right : LastRecordLawOf filtererFilter := lastRecordLaw_proven
/-- The filters after one that gives another record still see the old one; filter 1 says no to record 7 only. -/
theorem lgLastRecord_wrong1 : ¬LastRecordLawOf filterFirst := fun h => absurd (h (fun f r => if f = 0 then .rcd 7 else if r = 7 then .no else .yes) (fun _ => true) [0, 1] 3 4 (by decide)) (by decide +kernel)
theorem lgLastRecord_wrong2 : ¬LastRecordLawOf filterTrue := fun h => absurd (h (fun _ _ => .yes) (fun _ => true) [0] 3 4 (by decide)) (by decide +kernel)

def LevelNameLawOf (g : World Names V → V × V → M Names V Unit) : Prop := ∀ (s : Names) (l : Int) (t : T), ∃ s', g lvW (.int l, .at 2 t) s = (.ok (), s') ∧ getLevelName lvW (.int l) s' = (.ok (.at 2 t), s') ∧ getLevelName lvW (.at 2 t) s' = (.ok (.int l), s') ∧
  (∀ l', l' ≠ l → (getLevelName lvW (.int l') s').1 = (getLevelName lvW (.int l') s).1) ∧ (∀ t', t' ≠ t → (getLevelName lvW (.at 2 t') s').1 = (getLevelName lvW (.at 2 t') s).1)
theorem levelNameLawOf_right : LevelNameLawOf addLevelName := levelNameLaw_proven
/-- addLevelName that keeps the name for the level but not the level for the name; one the other way round -/
def addName {U O : Type} (W : World U O) : O × O → M U O Unit := fun (l, t) => do_ W "_[_] = _" [W.glob "_levelToName", l, t]
def addLevel {U O : Type} (W : World U O) : O × O → M U O Unit := fun (l, t) => do_ W "_[_] = _" [W.glob "_nameToLevel", t, l]
theorem lgLevelNames_wrong1 : ¬LevelNameLawOf addName := fun h => by
  obtain ⟨s', a, _, b, _⟩ := h ⟨fun _ => none, fun _ => none⟩ 5 (cs "A"); cases a
  have := congrArg Prod.fst b; revert this; decide +kernel
theorem lgLevelNames_wrong2 : ¬LevelNameLawOf addLevel := fun h => by
  obtain ⟨s', a, b, _⟩ := h ⟨fun _ => none, fun _ => none⟩ 5 (cs "A"); cases a
  have := congrArg Prod.fst b; revert this; decide +kernel

def DollarValidLawOf (g : World (List V) V → Nat → V → M (List V) V Unit) : Prop := ∀ (l : List Tok) (has : T → Bool) (n : Nat), (∀ x ∈ l, x.field ≠ some []) → l.length < n →
  ((g (doW l has) n (ob 0) []).1 = .ok () ↔ (∀ x ∈ l, x ≠ .bare) ∧ ∃ x ∈ l, x.field ≠ none) ∧
  ((g (doW l has) n (ob 0) []).1 = .ok () → (∀ x ∈ l, ∀ f, x.field = some f → has f = true) → ∃ v, (dollarFormat_ (doW l has) (ob 0, ob 1) []).1 = .ok v)
theorem dollarValidLawOf_right : DollarValidLawOf dollarValidate := dollarValidLaw_proven
/-- validate that also accepts a format without fields -/
def dollarLoose {U O : Type} (W : World U O) (n : Nat) : O → M U O Unit := fun self => do
  let _ ← over W n (← W.call "_.finditer(_)" [← now W "Template.pattern", ← W.attr "_fmt" self]) false (dollarPart W)
/-- validate that accepts everything -/
def dollarAny {U O : Type} (_ : World U O) (_ : Nat) : O → M U O Unit := fun _ => return ()
theorem lgDollarValid_wrong1 : ¬DollarValidLawOf dollarLoose := fun h => by
  have := ((h [] (fun _ => true) 2 (by simp) (by decide)).1).1 (by decide +kernel); simp at this
theorem lgDollarValid_wrong2 : ¬DollarValidLawOf dollarAny := fun h => by
  have := (((h [.bare] (fun _ => true) 2 (by simp [Tok.field]) (by decide)).1).1 rfl).1 .bare List.mem_cons_self; exact this rfl
end PyLean.TextLibs.Lg
