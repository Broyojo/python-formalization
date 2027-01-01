import PyLean.CoreLibs.Syo.Model

/-! What the functions of Syo give (Python/sysmodule.c, CPython 3.15.2), the proof, and functions that the laws refuse -/

namespace PyLean.CoreLibs.Syo
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

structure Fns where
  getWarn : ∀ {O S : Type}, World O S → St S → Option O × St S
  reset : ∀ {O S : Type}, World O S → Bool → St S → St S
  addWarnErr : ∀ {O S : Type}, World O S → O → St S → Int × St S
  addWarnUnicode : ∀ {O S : Type}, World O S → O → St S → St S
  addWarn : ∀ {O S : Type}, World O S → Bool → List Nat → St S → St S
  hasWarn : ∀ {O S : Type}, World O S → St S → Int × St S
  getX : ∀ {O S : Type}, World O S → St S → Option O × St S
  addXErr : ∀ {O S : Type}, World O S → List Nat → St S → Int × St S
  addX : ∀ {O S : Type}, World O S → Bool → List Nat → St S → St S
  getXPublic : ∀ {O S : Type}, World O S → St S → Option O × St S
def fns : Fns := ⟨fun W => getWarn_ W, fun W => reset_ W, fun W => addWarnErr_ W, fun W => addWarnUnicode_ W, fun W => addWarn_ W, fun W => hasWarn_ W, fun W => getX_ W, fun W => addXErr_ W, fun W => addX_ W, fun W => getXPublic_ W⟩

section
variable {O S : Type} (W : World O S)
/-- The object that sys has under this name when it is of the right kind, else a new one, which is stored there; or the first exception -/
def Got (key : T) (right : O → Bool) (new : S → Except Err O × S) (s : St S) (r : Option O × St S) : Prop :=
  (∀ e x, W.lookup key s.out = (.error e, x) → r = (none, ⟨some e, x⟩)) ∧
  ∀ v x, W.lookup key s.out = (.ok v, x) → (∀ o, v = some o → right o = true → r = (some o, ⟨s.exc, x⟩)) ∧
    ((∀ o, v = some o → right o = false) → (∀ e y, new x = (.error e, y) → r = (none, ⟨some e, y⟩)) ∧
      ∀ o y, new x = (.ok o, y) → (∀ e z, W.store key o y = (.error e, z) → r = (none, ⟨some e, z⟩)) ∧ ∀ z, W.store key o y = (.ok (), z) → r = (some o, ⟨s.exc, z⟩))
/-- dict[name] = value is the last step. -/
def Put (d name value : O) (exc : Option Err) (x : S) (r : Int × St S) : Prop :=
  (∀ e y, W.setItem d name value x = (.error e, y) → r = (-1, ⟨some e, y⟩)) ∧ ∀ y, W.setItem d name value x = (.ok (), y) → r = (0, ⟨exc, y⟩)
end

structure Law (F : Fns) : Prop where
  getWarn : ∀ {O S : Type} (W : World O S) s, Got W (cs "warnoptions") W.isList W.newList s (F.getWarn W s)
  reset : ∀ {O S : Type} (W : World O S) s, F.reset W false s = ⟨s.exc, W.dropWarn s.out⟩ ∧
    (∀ e x, W.lookup (cs "warnoptions") s.out = (.error e, x) → F.reset W true s = ⟨none, x⟩) ∧
    ∀ v x, W.lookup (cs "warnoptions") s.out = (.ok v, x) → (∀ o, v = some o → W.isList o = true → F.reset W true s = ⟨s.exc, W.empty o x⟩) ∧ ((∀ o, v = some o → W.isList o = false) → F.reset W true s = ⟨s.exc, x⟩)
  addWarnErr : ∀ {O S : Type} (W : World O S) o s, let r := F.addWarnErr W o s
    (∀ t, F.getWarn W s = (none, t) → r = (-1, t)) ∧
    ∀ l t, F.getWarn W s = (some l, t) → (∀ e x, W.append l o t.out = (.error e, x) → r = (-1, ⟨some e, x⟩)) ∧ ∀ x, W.append l o t.out = (.ok (), x) → r = (0, ⟨t.exc, x⟩)
  addWarnUnicode : ∀ {O S : Type} (W : World O S) o s, ∀ n t, F.addWarnErr W o s = (n, t) → (n < 0 → F.addWarnUnicode W o s = ⟨none, t.out⟩) ∧ (0 ≤ n → F.addWarnUnicode W o s = t)
  addWarn : ∀ {O S : Type} (W : World O S) t s, F.addWarn W false t s = ⟨s.exc, W.keepWarn t s.out⟩ ∧
    (∀ e x, W.wide t s.out = (.error e, x) → F.addWarn W true t s = ⟨some e, x⟩) ∧ ∀ u x, W.wide t s.out = (.ok u, x) → F.addWarn W true t s = F.addWarnUnicode W u ⟨s.exc, x⟩
  hasWarn : ∀ {O S : Type} (W : World O S) s, let r := F.hasWarn W s
    (∀ e x, W.lookup (cs "warnoptions") s.out = (.error e, x) → r = (0, ⟨none, x⟩)) ∧
    ∀ v x, W.lookup (cs "warnoptions") s.out = (.ok v, x) → ((∃ o, v = some o ∧ W.isList o = true ∧ W.size o x ≠ 0) → r = (1, ⟨s.exc, x⟩)) ∧
      ((∀ o, v = some o → W.isList o = true → W.size o x = 0) → r = (0, ⟨s.exc, x⟩))
  getX : ∀ {O S : Type} (W : World O S) s, Got W (cs "_xoptions") W.isDict W.newDict s (F.getX W s)
  addXErr : ∀ {O S : Type} (W : World O S) t s, let r := F.addXErr W t s
    (∀ u, F.getX W s = (none, u) → r = (-1, u)) ∧
    ∀ d u, F.getX W s = (some d, u) →
      (61 ∉ t → (∀ e x, W.wide t u.out = (.error e, x) → r = (-1, ⟨some e, x⟩)) ∧ ∀ name x, W.wide t u.out = (.ok name, x) → Put W d name W.true_ u.exc x r) ∧
      ∀ a b, t = a ++ 61 :: b → 61 ∉ a → (∀ e x, W.wide a u.out = (.error e, x) → r = (-1, ⟨some e, x⟩)) ∧
        ∀ name x, W.wide a u.out = (.ok name, x) → (∀ e y, W.wide b x = (.error e, y) → r = (-1, ⟨some e, y⟩)) ∧ ∀ value y, W.wide b x = (.ok value, y) → Put W d name value u.exc y r
  addX : ∀ {O S : Type} (W : World O S) t s, F.addX W false t s = ⟨s.exc, W.keepX t s.out⟩ ∧
    ∀ n u, F.addXErr W t s = (n, u) → (n < 0 → F.addX W true t s = ⟨none, u.out⟩) ∧ (0 ≤ n → F.addX W true t s = u)
  getXPublic : ∀ {O S : Type} (W : World O S) s, F.getXPublic W s = F.getX W s

theorem first_none : ∀ t : List Nat, 61 ∉ t → t.dropWhile (· ≠ 61) = []
  | [], _ => rfl
  | c :: t, h => by
    have n : c ≠ 61 := fun e => h (by rw [e]; exact List.mem_cons_self)
    have r := first_none t fun q => h (List.mem_cons_of_mem _ q)
    simp only [List.dropWhile, n, ne_eq, not_false_eq_true, decide_true]; exact r
theorem first_some : ∀ (a b : List Nat), 61 ∉ a → (a ++ 61 :: b).dropWhile (· ≠ 61) = 61 :: b ∧ (a ++ 61 :: b).takeWhile (· ≠ 61) = a
  | [], b, _ => by constructor <;> simp
  | c :: a, b, h => by
    have n : c ≠ 61 := fun e => h (by rw [e]; exact List.mem_cons_self)
    have r := first_some a b fun q => h (List.mem_cons_of_mem _ q)
    simp only [List.cons_append, List.dropWhile, List.takeWhile, n, ne_eq, not_false_eq_true, decide_true]
    exact ⟨r.1, congrArg (c :: ·) r.2⟩
theorem put_ok {O S : Type} (W : World O S) (d name value : O) (e : Option Err) (x : S) : Put W d name value e x (putX_ W d name value ⟨e, x⟩) :=
  ⟨fun e y h => by simp only [putX_, h], fun y h => by simp only [putX_, h]⟩
theorem law : Law fns where
  getWarn W s := by
    dsimp only [fns]
    refine ⟨fun e x h => by simp only [getWarn_, h], fun v x h => ⟨fun o q i => by subst q; simp only [getWarn_, h, i, Bool.true_eq_false, if_false], fun n => ?_⟩⟩
    have e : getWarn_ W s = freshWarn_ W ⟨s.exc, x⟩ := by
      cases v with
      | none => simp only [getWarn_, h]
      | some o => simp only [getWarn_, h, n o rfl, if_true]
    rw [e]
    exact ⟨fun e y g => by simp only [freshWarn_, g], fun o y g => ⟨fun e z k => by simp only [freshWarn_, g, k], fun z k => by simp only [freshWarn_, g, k]⟩⟩
  reset W s := by
    dsimp only [fns]
    refine ⟨by simp only [reset_, if_true], fun e x h => by simp only [reset_, h, Bool.true_eq_false, if_false], fun v x h => ⟨fun o q i => by subst q; simp only [reset_, h, i, Bool.true_eq_false, if_false, if_true], fun n => ?_⟩⟩
    cases v with
    | none => simp only [reset_, h, Bool.true_eq_false, if_false]
    | some o => simp only [reset_, h, n o rfl, Bool.true_eq_false, Bool.false_eq_true, if_false]
  addWarnErr W o s := by
    dsimp only [fns]
    exact ⟨fun t h => by simp only [addWarnErr_, h], fun l t h => ⟨fun e x g => by simp only [addWarnErr_, h, g], fun x g => by simp only [addWarnErr_, h, g]⟩⟩
  addWarnUnicode W o s n t h := by
    dsimp only [fns] at h ⊢
    unfold addWarnUnicode_
    rw [h]
    exact ⟨fun l => if_pos l, fun l => if_neg (by dsimp only; omega)⟩
  addWarn W t s := by
    dsimp only [fns]
    exact ⟨by simp only [addWarn_, if_true], fun e x h => by simp only [addWarn_, h, Bool.true_eq_false, if_false], fun u x h => by simp only [addWarn_, h, Bool.true_eq_false, if_false]⟩
  hasWarn W s := by
    dsimp only [fns]
    refine ⟨fun e x h => by simp only [hasWarn_, h], fun v x h => ⟨fun q => ?_, fun n => ?_⟩⟩
    · obtain ⟨o, q, i, z⟩ := q
      subst q; simp only [hasWarn_, h]; rw [if_pos ⟨i, by omega⟩]
    · cases v with
      | none => simp only [hasWarn_, h]
      | some o => simp only [hasWarn_, h]; rw [if_neg fun c => by have := n o rfl c.1; omega]
  getX W s := by
    dsimp only [fns]
    refine ⟨fun e x h => by simp only [getX_, h], fun v x h => ⟨fun o q i => by subst q; simp only [getX_, h, i, Bool.true_eq_false, if_false], fun n => ?_⟩⟩
    have e : getX_ W s = freshX_ W ⟨s.exc, x⟩ := by
      cases v with
      | none => simp only [getX_, h]
      | some o => simp only [getX_, h, n o rfl, if_true]
    rw [e]
    exact ⟨fun e y g => by simp only [freshX_, g], fun o y g => ⟨fun e z k => by simp only [freshX_, g, k], fun z k => by simp only [freshX_, g, k]⟩⟩
  addXErr W t s := by
    dsimp only [fns]
    refine ⟨fun u h => by simp only [addXErr_, h], fun d u h => ⟨fun n => ?_, fun a b q n => ?_⟩⟩
    · have f := first_none t n
      refine ⟨fun e x g => by unfold addXErr_; rw [h]; dsimp only; rw [f]; dsimp only; rw [g], fun name x g => ?_⟩
      have e : addXErr_ W t s = putX_ W d name W.true_ ⟨u.exc, x⟩ := by unfold addXErr_; rw [h]; dsimp only; rw [f]; dsimp only; rw [g]
      rw [e]; exact put_ok ..
    · subst q
      have f := first_some a b n
      refine ⟨fun e x g => by unfold addXErr_; rw [h]; dsimp only; rw [f.1]; dsimp only; rw [f.2, g], fun name x g => ⟨fun e y k => by unfold addXErr_; rw [h]; dsimp only; rw [f.1]; dsimp only; rw [f.2, g]; dsimp only; rw [k], fun value y k => ?_⟩⟩
      have e : addXErr_ W (a ++ 61 :: b) s = putX_ W d name value ⟨u.exc, y⟩ := by unfold addXErr_; rw [h]; dsimp only; rw [f.1]; dsimp only; rw [f.2, g]; dsimp only; rw [k]
      rw [e]; exact put_ok ..
  addX W t s := by
    dsimp only [fns]
    refine ⟨by simp only [addX_, if_true], fun n u h => ?_⟩
    unfold addX_
    rw [if_neg (by decide), h]
    exact ⟨fun l => if_pos l, fun l => if_neg (by dsimp only; omega)⟩
  getXPublic _ _ := rfl

/-! ### Wrong functions. Objects are lists of numbers: [0] is a list with one item, [1] a dict, [2] a list without items, [3] another object. The state is the kind of what sys has (4: none, 5: an exception) and the calls. -/
namespace Wrong
abbrev S0 := Nat × List (List Nat)
def W0 : World (List Nat) S0 where
  lookup _ x := (if x.1 = 5 then .error ("KeyError", []) else if x.1 = 4 then .ok none else .ok (some [x.1]), x)
  store k o x := (.ok (), x.1, x.2 ++ [k.map Char.toNat, o])
  isList o := o = [0] ∨ o = [2] ∨ o = [20]
  isDict o := o = [1] ∨ o = [21]
  newList x := (.ok [20], x)
  newDict x := (.ok [21], x)
  append l o x := (if o = [9] then .error ("MemoryError", []) else .ok (), x.1, x.2 ++ [[50], l, o])
  size o _ := if o = [0] then 1 else 0
  empty o x := (x.1, x.2 ++ [[51], o])
  wide t x := (if 99 ∈ t then .error ("ValueError", []) else .ok t, x)
  setItem d k v x := (.ok (), x.1, x.2 ++ [[52], d, k, v])
  true_ := [1, 1]
  keepWarn t x := (x.1, x.2 ++ [[53], t])
  keepX t x := (x.1, x.2 ++ [[54], t])
  dropWarn x := (x.1, x.2 ++ [[55]])
def see (s : St S0) : Option Err × S0 := (s.exc, s.out)
def see2 {A : Type} (r : A × St S0) : A × Option Err × S0 := (r.1, see r.2)
def s0 (n : Nat) : St S0 := ⟨none, n, []⟩
/-- -X a=b=c is the name a and the value b=c. -/
theorem addX_use : see (addX_ W0 true [97, 61, 98, 61, 100] (s0 1)) = (none, 1, [[52], [1], [97], [98, 61, 100]]) := by decide +kernel

/-! A wrong kind stays; the new list is not stored; an empty list is made anew -/
theorem getWarn_wrong1 : ¬Law { fns with getWarn := fun W => getWarn_ { W with isList := fun _ => true } } := fun q => absurd (congrArg see2 ((((q.getWarn W0 (s0 3)).2 _ _ rfl).2 (fun o h => by cases h; rfl)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem getWarn_wrong2 : ¬Law { fns with getWarn := fun W => getWarn_ { W with store := fun _ _ x => (.ok (), x) } } := fun q => absurd (congrArg see2 ((((q.getWarn W0 (s0 4)).2 _ _ rfl).2 (fun o h => by cases h)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem getWarn_wrong3 : ¬Law { fns with getWarn := fun W => getWarn_ { W with lookup := fun k x => match W.lookup k x with | (.error _, x) => (.ok none, x) | r => r } } := fun q => absurd (congrArg see2 ((q.getWarn W0 (s0 5)).1 _ _ rfl)) (by decide +kernel)
/-! The list of before the start stays; an exception comes out; another object is emptied too -/
theorem reset_wrong1 : ¬Law { fns with reset := fun W t s => if t then reset_ W t s else s } := fun q => absurd (congrArg see (q.reset W0 (s0 0)).1) (by decide +kernel)
theorem reset_wrong2 : ¬Law { fns with reset := fun W t s => match t, W.lookup (cs "warnoptions") s.out with | true, (.error e, x) => ⟨some e, x⟩ | _, _ => reset_ W t s } := fun q => absurd (congrArg see ((q.reset W0 (s0 5)).2.1 _ _ rfl)) (by decide +kernel)
theorem reset_wrong3 : ¬Law { fns with reset := fun W => reset_ { W with isList := fun _ => true } } := fun q => absurd (congrArg see (((q.reset W0 (s0 3)).2.2 _ _ rfl).2 (fun o h => by cases h; rfl))) (by decide +kernel)
theorem addWarnErr_wrong1 : ¬Law { fns with addWarnErr := fun W o s => (0, (addWarnErr_ W o s).2) } := fun q => absurd (congrArg see2 (((q.addWarnErr W0 [9] (s0 0)).2 _ _ rfl).1 _ _ rfl)) (by decide +kernel)
theorem addWarnErr_wrong2 : ¬Law { fns with addWarnErr := fun W o s => addWarnErr_ { W with append := fun _ _ x => (.ok (), x) } o s } := fun q => absurd (congrArg see2 (((q.addWarnErr W0 [8] (s0 0)).2 _ _ rfl).2 _ rfl)) (by decide +kernel)
theorem addWarnErr_wrong3 : ¬Law { fns with addWarnErr := fun W o s => addWarnErr_ W o ((reset_ W true s)) } := fun q => absurd (congrArg see2 (((q.addWarnErr W0 [8] (s0 0)).2 _ _ rfl).2 _ rfl)) (by decide +kernel)
theorem addWarnUnicode_wrong1 : ¬Law { fns with addWarnUnicode := fun W o s => (addWarnErr_ W o s).2 } := fun q => absurd (congrArg see ((q.addWarnUnicode W0 [9] (s0 0) _ _ rfl).1 (by decide +kernel))) (by decide +kernel)
theorem addWarnUnicode_wrong2 : ¬Law { fns with addWarnUnicode := fun _ _ s => s } := fun q => absurd (congrArg see ((q.addWarnUnicode W0 [8] (s0 0) _ _ rfl).2 (by decide +kernel))) (by decide +kernel)
/-! Nothing is kept before the start; the ValueError of the text is dropped; the text is not added -/
theorem addWarn_wrong1 : ¬Law { fns with addWarn := fun W t => addWarn_ { W with keepWarn := fun _ x => x } t } := fun q => absurd (congrArg see (q.addWarn W0 [5] (s0 0)).1) (by decide +kernel)
theorem addWarn_wrong2 : ¬Law { fns with addWarn := fun W t l s => ⟨none, (addWarn_ W t l s).out⟩ } := fun q => absurd (congrArg see ((q.addWarn W0 [99] (s0 0)).2.1 _ _ rfl)) (by decide +kernel)
theorem addWarn_wrong3 : ¬Law { fns with addWarn := fun W t l s => if t then s else addWarn_ W t l s } := fun q => absurd (congrArg see ((q.addWarn W0 [5] (s0 0)).2.2 _ _ rfl)) (by decide +kernel)
/-! 1 for an empty list, 1 for another object, an exception comes out -/
theorem hasWarn_wrong1 : ¬Law { fns with hasWarn := fun W => hasWarn_ { W with size := fun _ _ => 1 } } := fun q => absurd (congrArg see2 (((q.hasWarn W0 (s0 2)).2 _ _ rfl).2 fun o h _ => by cases h; rfl)) (by decide +kernel)
theorem hasWarn_wrong2 : ¬Law { fns with hasWarn := fun W => hasWarn_ { W with isList := fun _ => true, size := fun _ _ => 1 } } := fun q => absurd (congrArg see2 (((q.hasWarn W0 (s0 3)).2 _ _ rfl).2 fun o h i => by cases h; cases i)) (by decide +kernel)
theorem hasWarn_wrong3 : ¬Law { fns with hasWarn := fun W s => match W.lookup (cs "warnoptions") s.out with | (.error e, x) => (-1, ⟨some e, x⟩) | _ => hasWarn_ W s } := fun q => absurd (congrArg see2 ((q.hasWarn W0 (s0 5)).1 _ _ rfl)) (by decide +kernel)
theorem getX_wrong1 : ¬Law { fns with getX := fun W => getX_ { W with isDict := fun _ => true } } := fun q => absurd (congrArg see2 ((((q.getX W0 (s0 3)).2 _ _ rfl).2 (fun o h => by cases h; rfl)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem getX_wrong2 : ¬Law { fns with getX := fun W => getX_ { W with store := fun k => W.store ('w' :: k) } } := fun q => absurd (congrArg see2 ((((q.getX W0 (s0 4)).2 _ _ rfl).2 (fun o h => by cases h)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem getX_wrong3 : ¬Law { fns with getX := fun W => getX_ { W with newDict := W.newList } } := fun q => absurd (congrArg see2 ((((q.getX W0 (s0 4)).2 _ _ rfl).2 (fun o h => by cases h)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
/-! Another value than True; the '=' is in the value; the last '=' divides -/
theorem addXErr_wrong1 : ¬Law { fns with addXErr := fun W => addXErr_ { W with setItem := fun d k _ => W.setItem d k k } } := fun q => absurd (congrArg see2 ((((q.addXErr W0 [5] (s0 1)).2 _ _ rfl).1 (by decide)).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem addXErr_wrong2 : ¬Law { fns with addXErr := fun W t => addXErr_ W (if 61 ∈ t then t.takeWhile (· ≠ 61) ++ 61 :: t.dropWhile (· ≠ 61) else t) } := fun q => absurd (congrArg see2 (((((q.addXErr W0 [5, 61, 6] (s0 1)).2 _ _ rfl).2 [5] [6] rfl (by decide)).2 _ _ rfl).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem addXErr_wrong3 : ¬Law { fns with addXErr := fun W t => addXErr_ W (t.takeWhile (· ≠ 61) ++ 61 :: (t.reverse.takeWhile (· ≠ 61)).reverse) } := fun q => absurd (congrArg see2 (((((q.addXErr W0 [5, 61, 6, 61, 7] (s0 1)).2 _ _ rfl).2 [5] [6, 61, 7] rfl (by decide)).2 _ _ rfl).2 _ _ rfl |>.2 _ rfl)) (by decide +kernel)
theorem addX_wrong1 : ¬Law { fns with addX := fun W t => addX_ { W with keepX := W.keepWarn } t } := fun q => absurd (congrArg see (q.addX W0 [5] (s0 1)).1) (by decide +kernel)
theorem addX_wrong2 : ¬Law { fns with addX := fun W t l s => if t then (addXErr_ W l s).2 else addX_ W t l s } := fun q => absurd (congrArg see (((q.addX W0 [99] (s0 1)).2 _ _ rfl).1 (by decide +kernel))) (by decide +kernel)
theorem getXPublic_wrong : ¬Law { fns with getXPublic := fun W => getWarn_ W } := fun q => absurd (congrArg see2 (q.getXPublic W0 (s0 1))) (by decide +kernel)
end Wrong
end PyLean.CoreLibs.Syo
