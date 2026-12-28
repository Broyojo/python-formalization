import PyLean.CoreLibs.ValMod.Rich
import PyLean.CoreLibs.ValMod.Request
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.NetMod.RqAuth
import PyLean.CoreLibs.NetMod.RqCore
import PyLean.CoreLibs.NetMod.RpRules

/-! Small functions of urllib.request and urllib.robotparser on actual values -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### Passwords: is one URL below the other -/

/-- An authority and a path -/
abbrev Red := T × T
def redV (r : Red) : V := .tup [.str r.1, .str r.2]
def optT : Option T → V | some t => .str t | none => .none
def redS (r : Option T × Red) : V := .tup [optT r.1, .str r.2.1, .str r.2.2]
def subC (n : String) (a : List V) : Option Bool := match n, a with
  | "_ == _", [.tup [.str a, .str b], .tup [.str c, .str d]] => some (a == c && b == d)
  | _, _ => none
table subC
abbrev Wis : World St V := vX txt (alsoT subC cmps)
def isT (n : String) (a : List V) : Option M1 := match n, a with | "_.is_suburi(_, _)", [s, b, t] => some (pmIsSub Wis (s, b, t)) | _, _ => none
table isT
abbrev Wis2 : World St V := vX (also isT txt) cmps
/-- `t` is `p`, or it goes on after `p` with a slash and something, where the slash is the last character of `p` if that is one -/
def Under (p t : T) : Prop := t = p ∨ ∃ b r, (p = b ++ [47] ∨ p = b ∧ ¬∃ q, p = q ++ [47]) ∧ t = b ++ 47 :: r
def slashed (p : T) : T := if p.getLast? = some 47 then p else p ++ [47]
theorem under_iff (p t : T) : Under p t ↔ t = p ∨ slashed p <+: t := by
  unfold Under slashed
  refine or_congr Iff.rfl ?_
  have h : p.getLast? = some 47 ↔ ∃ q, p = q ++ [47] := by rw [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨b, r, h1 | ⟨h1, h2⟩, rfl⟩
    · rw [ite_eq_left (h.2 ⟨b, h1⟩), h1]; exact ⟨r, by simp⟩
    · subst h1; rw [ite_eq_right (fun x => h2 (h.1 x))]; exact ⟨r, by simp⟩
  · rintro ⟨r, hr⟩
    by_cases h1 : p.getLast? = some 47
    · rw [ite_eq_left h1] at hr
      obtain ⟨q, hq⟩ := h.1 h1
      exact ⟨q, r, .inl hq, by rw [← hr, hq]; simp⟩
    · rw [ite_eq_right h1] at hr
      exact ⟨p, r, .inr ⟨rfl, fun x => h1 (h.2 x)⟩, by rw [← hr]; simp⟩
def underB (b t : Red) : Bool := b.1 == t.1 && (t.2 == b.2 || (slashed b.2).isPrefixOf t.2)
theorem underB_iff (b t : Red) : underB b t = true ↔ b.1 = t.1 ∧ Under b.2 t.2 := by
  unfold underB; rw [under_iff]; simp
theorem last_slice (p : T) : p.drop (bound p.length (-1)) = p.getLast?.toList := by
  unfold bound
  cases h : p.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at h; subst h; rfl
  | some c =>
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 h
    have : ((((q ++ [c]).length : Nat) : Int) + -1).toNat = q.length := by simp; omega
    simp only [show ¬(0 : Int) ≤ -1 by decide, ite_false, this]
    simp
theorem isSub_v (s : St) (b t : Red) : pmIsSub Wis (.name "self", redV b, redV t) s = (.ok (.bool (underB b t)), s) := by
  obtain ⟨a, p⟩ := b
  obtain ⟨c, q⟩ := t
  unfold pmIsSub redV underB
  run2 [Int.reduceLE, Int.reduceToNat, List.getElem?_cons_succ, List.getElem?_cons_zero, last_slice]
  by_cases h : a = c
  · subst h
    by_cases h2 : p = q
    · subst h2; simp
    · have h3 : (q == p) = false := by simp [Ne.symm h2]
      have h4 : (p.getLast?.toList != cs "/") = !decide (p.getLast? = some 47) := by
        rw [show cs "/" = [47] from rfl]
        cases p.getLast? with
        | none => rfl
        | some x => by_cases h : x = 47 <;> simp [bne, h]
      unfold slashed
      by_cases h5 : p.getLast? = some 47 <;> simp [h2, h3, h4, h5, pure_run, bind_run, show cs "/" = [47] from rfl] <;> rfl
  · simp [h]
/-- Two schemes that are both known must be the same. -/
def Agree (x y : Option T) : Prop := ∀ a b, x = some a → y = some b → a = b
def agreeB : Option T → Option T → Bool | some a, some b => a == b | _, _ => true
theorem agree_iff (x y : Option T) : agreeB x y = true ↔ Agree x y := by cases x <;> cases y <;> simp [agreeB, Agree]
theorem bound3 (a b c : V) : [a, b, c].drop (bound (0 + 1 + 1 + 1) 1) = [b, c] := rfl
theorem bound3' (a b c : V) : [a, b, c].drop (bound 3 1) = [b, c] := rfl
theorem isSubScheme_v (s : St) (b t : Option T × Red) : pmIsSubScheme Wis2 (.name "self", redS b, redS t) s = (.ok (.bool (agreeB b.1 t.1 && underB b.2 t.2)), s) := by
  obtain ⟨x, a, p⟩ := b
  obtain ⟨y, c, q⟩ := t
  have h := isSub_v s (a, p) (c, q)
  unfold redV at h
  unfold pmIsSubScheme redS
  cases x <;> cases y <;> run2 [optT, Int.reduceLE, Int.reduceToNat, List.getElem?_cons_succ, List.getElem?_cons_zero, bound3, bound3', h, agreeB, Bool.true_and]
  rename_i x y
  by_cases h : x = y <;> simp [h]

/-! ### Headers of a request -/

abbrev Hdrs := List (T × T)
def hdrV (h : Hdrs) : V := .dct (h.map fun p => (.str p.1, .str p.2))
def getV (k : V) : List (V × V) → Option V
  | [] => none
  | (x, v) :: l => match x, k with | .str a, .str b => if a = b then some v else getV k l | _, _ => getV k l
def setV (k v : V) : List (V × V) → List (V × V)
  | [] => [(k, v)]
  | (x, w) :: l => match x, k with | .str a, .str b => if a = b then (x, v) :: l else (x, w) :: setV k v l | _, _ => (x, w) :: setV k v l
def hdT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.get(_, _)", [.dct d, k, v] => some (pure ((getV k d).getD v))
  | "{**_, **_}", [.dct a, .dct b] => some (pure (.dct (b.foldl (fun d p => setV p.1 p.2 d) a)))
  | "_.items()", [.dct d] => some (pure (.lst (d.map fun p => .tup [p.1, p.2])))
  | "list(_)", [.lst l] => some (pure (.lst l))
  | _, _ => none
table hdT
def hdC (n : String) (a : List V) : Option Bool := match n, a with | "_ in _", [k, .dct d] => some (getV k d).isSome | _, _ => none
table hdC
abbrev Whd : World St V := vX (also hdT txt) (alsoT hdC cmps)
structure Hds where
  headers : Hdrs
  unred : Hdrs
def Hds.v (r : Hds) : V := .obj "Request" [("headers", hdrV r.headers), ("unredirected_hdrs", hdrV r.unred)]
theorem getV_v (k : T) (h : Hdrs) : getV (.str k) (h.map fun p => (.str p.1, .str p.2)) = (h.lookup k).map .str := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, getV, List.lookup_cons, ih]
    by_cases h : a = k
    · subst h; simp
    · have : (k == a) = false := by simp [Ne.symm h]
      simp [h, this]
theorem hasHeader_v (s : St) (r : Hds) (k : T) : rqHasHeader Whd (r.v, .str k) s = (.ok (.bool ((r.headers.lookup k).isSome || (r.unred.lookup k).isSome)), s) := by
  unfold rqHasHeader Hds.v hdrV
  run2 [getV_v]
  cases r.headers.lookup k <;> cases r.unred.lookup k <;> rfl
theorem getHeader_v (s : St) (r : Hds) (k : T) (d : Option V) : rqGetHeader Whd (r.v, .str k, d) s = (.ok (((r.headers.lookup k).orElse fun _ => r.unred.lookup k).elim (d.getD .none) .str), s) := by
  unfold rqGetHeader Hds.v hdrV
  run2 [getV_v]
  cases r.headers.lookup k <;> cases r.unred.lookup k <;> rfl

def setT (k v : T) : Hdrs → Hdrs
  | [] => [(k, v)]
  | (x, w) :: l => if x = k then (x, v) :: l else (x, w) :: setT k v l
theorem setV_v (k v : T) (h : Hdrs) : setV (.str k) (.str v) (h.map fun p => (.str p.1, .str p.2)) = (setT k v h).map fun p => (.str p.1, .str p.2) := by
  induction h with
  | nil => rfl
  | cons p h ih => obtain ⟨a, b⟩ := p; simp only [List.map_cons, setV, setT, ih]; split <;> rfl
theorem merge_v (h : Hdrs) : ∀ d : Hdrs, (h.map fun p => ((.str p.1, .str p.2) : V × V)).foldl (fun d p => setV p.1 p.2 d) (d.map fun p => (.str p.1, .str p.2)) = (h.foldl (fun d p => setT p.1 p.2 d) d).map fun p => (.str p.1, .str p.2) := by
  induction h with
  | nil => intro d; rfl
  | cons p h ih => intro d; simp only [List.map_cons, List.foldl_cons, setV_v, ih]
theorem mem_setT (k v x : T) (d : Hdrs) : x ∈ (setT k v d).map Prod.fst ↔ x = k ∨ x ∈ d.map Prod.fst := by
  induction d with
  | nil => simp [setT]
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    unfold setT
    by_cases h : a = k
    · subst h; simp
    · rw [ite_eq_right h, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]; constructor <;> rintro (h | h | h) <;> simp [h]
theorem nodup_setT (k v : T) (d : Hdrs) (h : (d.map Prod.fst).Nodup) : ((setT k v d).map Prod.fst).Nodup := by
  induction d with
  | nil => simp [setT]
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    unfold setT
    rw [List.map_cons, List.nodup_cons] at h
    by_cases h2 : a = k
    · rw [ite_eq_left h2, List.map_cons, List.nodup_cons]; exact h
    · rw [ite_eq_right h2, List.map_cons, List.nodup_cons, mem_setT]; exact ⟨fun h3 => h3.elim h2 h.1, ih h.2⟩
theorem lookup_setT (k v x : T) (d : Hdrs) : (setT k v d).lookup x = if x = k then some v else d.lookup x := by
  induction d with
  | nil =>
    unfold setT
    simp only [List.lookup_cons, List.lookup_nil]
    by_cases h : x = k
    · subst h; simp
    · have : (x == k) = false := by simp [h]
      simp [this, h]
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    unfold setT
    by_cases h : a = k
    · subst h; simp only [ite_true, List.lookup_cons]; by_cases h : x = a
      · subst h; simp
      · have : (x == a) = false := by simp [h]
        simp [this, h]
    · rw [ite_eq_right h]; simp only [List.lookup_cons, ih]
      by_cases h2 : x = a
      · subst h2; simp [h]
      · have : (x == a) = false := by simp [h2]
        simp [this]
def merged (r : Hds) : Hdrs := r.headers.foldl (fun d p => setT p.1 p.2 d) r.unred
theorem merge_keys (h : Hdrs) : ∀ d : Hdrs, (d.map Prod.fst).Nodup → ((h.foldl (fun d p => setT p.1 p.2 d) d).map Prod.fst).Nodup := by
  induction h with
  | nil => intro d h; exact h
  | cons p h ih => intro d hd; exact ih _ (nodup_setT _ _ _ hd)
theorem merge_lookup (h : Hdrs) (x : T) : (h.map Prod.fst).Nodup → ∀ d : Hdrs, (h.foldl (fun d p => setT p.1 p.2 d) d).lookup x = (h.lookup x).orElse fun _ => d.lookup x := by
  induction h with
  | nil => intro _ d; rfl
  | cons p h ih =>
    intro hn d
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    replace hn : a ∉ h.map Prod.fst ∧ (h.map Prod.fst).Nodup := hn
    rw [List.foldl_cons, ih hn.2, lookup_setT, List.lookup_cons]
    by_cases h2 : x = a
    · subst h2
      have : h.lookup x = none := by
        rw [List.lookup_eq_none_iff]; intro p hp; simp only [beq_eq_false_iff_ne, bne_iff_ne]
        intro h3; exact hn.1 (by rw [h3]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
      simp [this]
    · have : (x == a) = false := by simp [h2]
      simp [this, h2]
theorem items_v (s : St) (r : Hds) : rqHeaderItems Whd r.v s = (.ok (.lst ((merged r).map fun p => .tup [.str p.1, .str p.2])), s) := by
  unfold rqHeaderItems Hds.v hdrV merged
  run2 [merge_v, List.map_map]
  rfl
/-- Each name once, with its value in `headers`, else in `unredirected_hdrs` -/
theorem merged_is (r : Hds) (h1 : (r.headers.map Prod.fst).Nodup) (h2 : (r.unred.map Prod.fst).Nodup) :
    ((merged r).map Prod.fst).Nodup ∧ ∀ k, (merged r).lookup k = (r.headers.lookup k).orElse fun _ => r.unred.lookup k := ⟨merge_keys _ _ h2, fun k => merge_lookup _ k h1 _⟩

/-! ### Rules of robots.txt -/

structure Rule where
  path : T
  full : Bool
  allow : Bool
/-- As `RuleLine.__init__` leaves it: a matcher just if there is an asterisk in the path -/
def Rule.v (r : Rule) : V := .obj "RuleLine" [("path", .str r.path), ("fullmatch", .bool r.full), ("allowance", .bool r.allow), ("matcher", if 42 ∈ r.path then .name "matcher" else .none)]
theorem ruleStr_v (s : St) (r : Rule) : ruleStr Whd r.v s = (.ok (.str ((if r.allow = true then cs "Allow: " else cs "Disallow: ") ++ r.path ++ (if r.full = true then [36] else []))), s) := by
  unfold ruleStr Rule.v
  cases r.allow <;> cases r.full <;> run2 [] <;> rfl

/-- The path of a rule as a pattern: `*` is any text, the empty one too; every other character is itself. -/
inductive Fits : T → T → Prop
  | nil : Fits [] []
  | star (p a t : T) (h : Fits p t) : Fits (42 :: p) (a ++ t)
  | char (c : Nat) (p t : T) (hc : c ≠ 42) (h : Fits p t) : Fits (c :: p) (c :: t)
/-- The text before the first asterisk, and those after each one -/
def splitStar : T → T × List T
  | [] => ([], [])
  | c :: p => if c = 42 then ([], (splitStar p).1 :: (splitStar p).2) else (c :: (splitStar p).1, (splitStar p).2)
def FitS : List T → T → Prop
  | [], u => u = []
  | s :: ss, u => ∃ x y, u = x ++ s ++ y ∧ FitS ss y
theorem fits_split (p : T) : ∀ t, Fits p t ↔ ∃ y, t = (splitStar p).1 ++ y ∧ FitS (splitStar p).2 y := by
  induction p with
  | nil => intro t; constructor
           · intro h; cases h; exact ⟨[], rfl, rfl⟩
           · rintro ⟨y, rfl, h⟩; cases h; exact .nil
  | cons c p ih =>
    intro t
    by_cases hc : c = 42
    · subst hc
      have e : splitStar (42 :: p) = ([], (splitStar p).1 :: (splitStar p).2) := by simp [splitStar]
      rw [e]
      constructor
      · intro h
        cases h with
        | star _ a t h => obtain ⟨y, rfl, hy⟩ := (ih t).1 h; exact ⟨_, rfl, a, y, by simp, hy⟩
        | char _ _ _ hc => exact absurd rfl hc
      · rintro ⟨_, rfl, x, y, rfl, hy⟩
        have := Fits.star p x _ ((ih _).2 ⟨y, rfl, hy⟩)
        simpa using this
    · have e : splitStar (c :: p) = (c :: (splitStar p).1, (splitStar p).2) := by simp [splitStar, hc]
      rw [e]
      constructor
      · intro h
        cases h with
        | star => exact absurd rfl hc
        | char _ _ t _ h => obtain ⟨y, rfl, hy⟩ := (ih t).1 h; exact ⟨y, rfl, hy⟩
      · rintro ⟨y, rfl, hy⟩
        exact .char c p _ hc ((ih _).2 ⟨y, rfl, hy⟩)
/-- `(?>.*?s)`: the number of characters up to the end of the first `s`, and what follows -/
def firstAfter (s : T) : T → Option (Nat × T)
  | [] => if s.isPrefixOf [] then some (0, []) else none
  | c :: r => if s.isPrefixOf (c :: r) then some (s.length, (c :: r).drop s.length) else (firstAfter s r).map fun p => (p.1 + 1, p.2)
/-- `.*s`: the number of characters up to the end of the last `s` -/
def lastEnd (s : T) : T → Option Nat
  | [] => if s.isPrefixOf [] then some 0 else none
  | c :: r => match lastEnd s r with | some e => some (e + 1) | none => if s.isPrefixOf (c :: r) then some s.length else none
/-- The pattern that translate_pattern() makes of the texts after the asterisks, from the start of `u`; `full` for `fullmatch` -/
def restEnd (full : Bool) : List T → T → Option Nat
  | [], u => if full && !u.isEmpty then none else some 0
  | [s], u => if full then (if s.isSuffixOf u then some u.length else none) else lastEnd s u
  | s :: ss, u => match firstAfter s u with | some (e, r) => (restEnd full ss r).map (e + ·) | none => none
def matchEnd (full : Bool) (p t : T) : Option Nat := if (splitStar p).1.isPrefixOf t then (restEnd full (splitStar p).2 (t.drop (splitStar p).1.length)).map ((splitStar p).1.length + ·) else none
theorem first_is (s : T) : ∀ u, match firstAfter s u with
    | some (e, r) => ∃ x, u = x ++ s ++ r ∧ e = x.length + s.length ∧ ∀ x' y, u = x' ++ s ++ y → x.length ≤ x'.length
    | none => ∀ x' y, u ≠ x' ++ s ++ y := by
  intro u
  induction u with
  | nil =>
    unfold firstAfter
    cases s with
    | nil => exact ⟨[], rfl, rfl, fun _ _ _ => Nat.zero_le _⟩
    | cons a s => intro x' y h; simp at h
  | cons c r ih =>
    unfold firstAfter
    by_cases h : s.isPrefixOf (c :: r) = true
    · rw [ite_eq_left h]
      obtain ⟨y, hy⟩ := List.isPrefixOf_iff_prefix.1 h
      exact ⟨[], by rw [← hy]; simp, by simp, fun _ _ _ => Nat.zero_le _⟩
    · rw [ite_eq_right h]
      have h0 : ∀ y, c :: r ≠ s ++ y := fun y hy => h (List.isPrefixOf_iff_prefix.2 ⟨y, hy.symm⟩)
      cases h1 : firstAfter s r with
      | none =>
        rw [h1] at ih
        intro x' y hx
        cases x' with
        | nil => exact h0 y (by simpa using hx)
        | cons a x' => simp only [List.cons_append, List.cons.injEq] at hx; exact ih x' y hx.2
      | some p =>
        obtain ⟨e, r'⟩ := p
        rw [h1] at ih
        obtain ⟨x, h2, h3, h4⟩ := ih
        refine ⟨c :: x, by rw [h2]; simp, by simp [h3]; omega, fun x' y hx => ?_⟩
        cases x' with
        | nil => exact absurd (by simpa using hx) (h0 y)
        | cons a x' => simp only [List.cons_append, List.cons.injEq] at hx; have := h4 x' y hx.2; simpa using this
theorem last_is (s : T) : ∀ u, match lastEnd s u with
    | some e => ∃ x w, u = x ++ s ++ w ∧ e = x.length + s.length ∧ ∀ x' y, u = x' ++ s ++ y → x'.length ≤ x.length
    | none => ∀ x' y, u ≠ x' ++ s ++ y := by
  intro u
  induction u with
  | nil =>
    unfold lastEnd
    cases s with
    | nil => exact ⟨[], [], rfl, rfl, fun x' y h => by simp at h; simp [h.1]⟩
    | cons a s => intro x' y h; simp at h
  | cons c r ih =>
    unfold lastEnd
    cases h1 : lastEnd s r with
    | some e =>
      rw [h1] at ih
      obtain ⟨x, w, h2, h3, h4⟩ := ih
      refine ⟨c :: x, w, by rw [h2]; simp, by simp [h3]; omega, fun x' y hx => ?_⟩
      cases x' with
      | nil => exact Nat.zero_le _
      | cons a x' => simp only [List.cons_append, List.cons.injEq] at hx; have := h4 x' y hx.2; simpa using this
    | none =>
      rw [h1] at ih
      have h5 : ∀ a x' y, c :: r ≠ (a :: x') ++ s ++ y := fun a x' y hx => by
        simp only [List.cons_append, List.cons.injEq] at hx; exact ih x' y hx.2
      dsimp only
      by_cases h : s.isPrefixOf (c :: r) = true
      · rw [ite_eq_left h]
        obtain ⟨y, hy⟩ := List.isPrefixOf_iff_prefix.1 h
        refine ⟨[], y, by rw [← hy]; simp, by simp, fun x' y hx => ?_⟩
        cases x' with
        | nil => exact Nat.zero_le _
        | cons a x' => exact absurd hx (h5 a x' y)
      · rw [ite_eq_right h]
        intro x' y hx
        cases x' with
        | nil => exact h (List.isPrefixOf_iff_prefix.2 ⟨y, by simpa using hx.symm⟩)
        | cons a x' => exact h5 a x' y hx
/-- `v` is a part at the start of `u`, all of it if `full` -/
def Start (full : Bool) (v u : T) : Prop := ∃ w, u = v ++ w ∧ (full = true → w = [])
def Best (P : T → Prop) (full : Bool) (u : T) : Option Nat → Prop
  | some k => ∃ v, Start full v u ∧ P v ∧ v.length = k ∧ ∀ v', Start full v' u → P v' → v'.length ≤ k
  | none => ∀ v, Start full v u → ¬P v
theorem fitS_more {ss : List T} (h : ss ≠ []) (z y : T) (hy : FitS ss y) : FitS ss (z ++ y) := by
  match ss, h with
  | s :: ss, _ => obtain ⟨x, y', rfl, h⟩ := hy; exact ⟨z ++ x, y', by simp, h⟩
theorem rest_best (full : Bool) (ss : List T) : ∀ u, Best (FitS ss) full u (restEnd full ss u) := by
  induction ss with
  | nil =>
    intro u
    unfold restEnd
    cases full with
    | false => exact ⟨[], ⟨u, rfl, fun h => by cases h⟩, rfl, rfl, fun v' _ h => by cases h; exact Nat.le_refl _⟩
    | true =>
      cases u with
      | nil => exact ⟨[], ⟨[], rfl, fun _ => rfl⟩, rfl, rfl, fun v' _ h => by cases h; exact Nat.le_refl _⟩
      | cons c u => rintro v ⟨w, h, hw⟩ h2; cases h2; rw [hw rfl] at h; cases h
  | cons s ss ih =>
    intro u
    cases ss with
    | nil =>
      have one : ∀ v, FitS [s] v ↔ ∃ x, v = x ++ s := fun v => ⟨fun ⟨x, y, h, hy⟩ => ⟨x, by cases hy; simpa using h⟩, fun ⟨x, h⟩ => ⟨x, [], by simpa using h, rfl⟩⟩
      cases full with
      | true =>
        show Best _ _ _ (if s.isSuffixOf u then some u.length else none)
        have all : ∀ v, Start true v u ↔ v = u := fun v => ⟨fun ⟨w, h, hw⟩ => by rw [hw rfl] at h; simpa using h.symm, fun h => ⟨[], by simp [h], fun _ => rfl⟩⟩
        by_cases h : s.isSuffixOf u = true
        · rw [ite_eq_left h]
          obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.1 h
          exact ⟨u, (all u).2 rfl, (one u).2 ⟨x, hx.symm⟩, rfl, fun v' h _ => by rw [(all v').1 h]; exact Nat.le_refl _⟩
        · rw [ite_eq_right h]
          intro v hv hf
          obtain ⟨x, hx⟩ := (one v).1 hf
          exact h (List.isSuffixOf_iff_suffix.2 ⟨x, by rw [← hx, (all v).1 hv]⟩)
      | false =>
        show Best _ _ _ (lastEnd s u)
        have := last_is s u
        cases h : lastEnd s u with
        | some e =>
          rw [h] at this
          obtain ⟨x, w, h1, h2, h3⟩ := this
          refine ⟨x ++ s, ⟨w, h1, fun h => by cases h⟩, (one _).2 ⟨x, rfl⟩, by simp [h2], ?_⟩
          rintro v' ⟨w', h4, _⟩ hf
          obtain ⟨x', rfl⟩ := (one v').1 hf
          have := h3 x' w' h4
          simp [h2]; omega
        | none =>
          rw [h] at this
          rintro v ⟨w', h4, _⟩ hf
          obtain ⟨x', rfl⟩ := (one v).1 hf
          exact this x' w' h4
    | cons s2 ss =>
      show Best _ _ _ (match firstAfter s u with | some (e, r) => (restEnd full (s2 :: ss) r).map (e + ·) | none => none)
      have hs : s2 :: ss ≠ [] := by simp
      generalize s2 :: ss = ss at ih hs
      have h1 := first_is s u
      cases h : firstAfter s u with
      | none =>
        rw [h] at h1
        rintro v ⟨w, h2, _⟩ ⟨x, y, h3, _⟩
        exact h1 x (y ++ w) (by rw [h2, h3]; simp)
      | some p =>
        obtain ⟨e, r⟩ := p
        rw [h] at h1
        obtain ⟨x, h2, h3, h4⟩ := h1
        dsimp only
        have key : ∀ v, Start full v u → FitS (s :: ss) v → ∃ v2, Start full v2 r ∧ FitS ss v2 ∧ v.length = e + v2.length := by
          rintro v ⟨w, h5, h6⟩ ⟨x', y, h7, h8⟩
          have h9 := h4 x' (y ++ w) (by rw [h5, h7]; simp)
          have h10 : x ++ s ++ r = (x' ++ s) ++ (y ++ w) := by rw [← h2, h5, h7]; simp
          obtain ⟨z, hz⟩ : ∃ z, x' ++ s = x ++ s ++ z := by
            refine ⟨(x' ++ s).drop (x ++ s).length, ?_⟩
            have h11 := congrArg (List.take (x ++ s).length) h10
            rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at h11
            conv => lhs; rw [← List.take_append_drop (x ++ s).length (x' ++ s)]
            rw [← h11]
          rw [hz, List.append_assoc (x ++ s)] at h10
          have h12 := List.append_cancel_left h10
          refine ⟨z ++ y, ⟨w, by rw [h12]; simp, h6⟩, fitS_more hs z y h8, ?_⟩
          have := congrArg List.length hz
          rw [h7]; simp at this ⊢; omega
        have h5 := ih r
        cases h6 : restEnd full ss r with
        | none =>
          rw [h6] at h5
          intro v hv hf
          obtain ⟨v2, h7, h8, _⟩ := key v hv hf
          exact h5 v2 h7 h8
        | some k =>
          rw [h6] at h5
          obtain ⟨v2, ⟨w, h7, h8⟩, h9, h10, h11⟩ := h5
          refine ⟨x ++ s ++ v2, ⟨w, by rw [h2, h7]; simp, h8⟩, ⟨x, v2, rfl, h9⟩, by simp [h3, h10]; omega, fun v' hv hf => ?_⟩
          obtain ⟨v3, h12, h13, h14⟩ := key v' hv hf
          have := h11 v3 h12 h13
          show v'.length ≤ e + k
          omega
theorem match_best (full : Bool) (p t : T) : Best (Fits p) full t (matchEnd full p t) := by
  unfold matchEnd
  generalize h0 : splitStar p = q
  obtain ⟨a, ss⟩ := q
  have hf := fits_split p
  rw [h0] at hf
  dsimp only at hf ⊢
  by_cases h : a.isPrefixOf t = true
  · rw [ite_eq_left h]
    obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
    rw [List.drop_left]
    have h1 := rest_best full ss u
    have key : ∀ v, Start full v (a ++ u) → Fits p v → ∃ y, v = a ++ y ∧ Start full y u ∧ FitS ss y := by
      rintro v ⟨w, h2, h3⟩ h4
      obtain ⟨y, rfl, hy⟩ := (hf v).1 h4
      rw [List.append_assoc] at h2
      exact ⟨y, rfl, ⟨w, List.append_cancel_left h2, h3⟩, hy⟩
    cases h2 : restEnd full ss u with
    | none =>
      rw [h2] at h1
      intro v hv h3
      obtain ⟨y, _, h4, h5⟩ := key v hv h3
      exact h1 y h4 h5
    | some k =>
      rw [h2] at h1
      obtain ⟨y, ⟨w, h3, h4⟩, h5, h6, h7⟩ := h1
      refine ⟨a ++ y, ⟨w, by rw [h3]; simp, h4⟩, (hf _).2 ⟨y, rfl, h5⟩, by simp [h6], fun v' hv h8 => ?_⟩
      obtain ⟨y', rfl, h9, h10⟩ := key v' hv h8
      have := h7 y' h9 h10
      simp; omega
  · rw [ite_eq_right h]
    rintro v ⟨w, h2, _⟩ h4
    obtain ⟨y, rfl, _⟩ := (hf v).1 h4
    exact h (List.isPrefixOf_iff_prefix.2 ⟨y ++ w, by rw [h2]; simp⟩)
def ruT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.matcher(_)", [.obj _ [(_, .str p), (_, .bool f), _, _], .str t] => some (pure (match matchEnd f p t with | some e => .mat t 0 e [] | none => .none))
  | "_.end()", [.mat _ _ j _] => some (pure (.int j))
  | _, _ => none
table ruT
abbrev Wru : World St V := vX (also ruT txt) cmps
def endV : Option Nat → V | some k => .int (k + 1) | none => .int 0
theorem split_none {p : T} (h : 42 ∉ p) : splitStar p = (p, []) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [List.mem_cons, not_or] at h; simp [splitStar, ih h.2, Ne.symm h.1]
theorem applies_v (s : St) (r : Rule) (t : T) : ruleAppliesTo Wru (r.v, .str t) s = (.ok (endV (matchEnd r.full r.path t)), s) := by
  obtain ⟨p, f, a⟩ := r
  unfold ruleAppliesTo Rule.v
  by_cases h : 42 ∈ p
  · run2 [h, ite_true, show isNoneV (.name "matcher") = false from rfl]
    cases matchEnd f p t <;> run2 [endV]
  · run2 [h, ite_false]
    have e : matchEnd f p t = if f = true then (if t = p then some p.length else none) else if p.isPrefixOf t then some p.length else none := by
      unfold matchEnd
      rw [split_none h]
      unfold restEnd
      cases f with
      | false => simp
      | true =>
        by_cases h2 : p.isPrefixOf t = true
        · obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 h2
          cases u <;> simp
        · have : t ≠ p := fun h => h2 (by rw [h]; simp)
          simp [h2, this]
    rw [e]
    cases f
    · by_cases h2 : p.isPrefixOf t = true <;> run2 [h2, endV]
      all_goals rfl
    · by_cases h2 : t = p <;> run2 [h2, endV]
      all_goals simp [h2]
      all_goals rfl

/-! ### Entries of robots.txt -/

structure Ent where
  agents : List T
  rules : List V := []
  delay : V := .none
  rate : V := .none
def Ent.v (e : Ent) : V := .obj "Entry" [("useragents", .lst (e.agents.map .str)), ("rulelines", .lst e.rules), ("delay", e.delay), ("req_rate", e.rate)]
def enT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.split(_)", [.str t, .str [d]] => some (pure (.lst ((fields d t).map .str)))
  | _, _ => none
table enT
def hasText (k : T) : List V → Bool
  | [] => false
  | .str t :: l => t == k || hasText k l
  | _ :: l => hasText k l
def enC (n : String) (a : List V) : Option Bool := match n, a with | "_ in _", [.str k, .lst l] => some (hasText k l) | _, _ => none
table enC
abbrev Wen : World St V := vX (also enT txt) (alsoT enC cmps)
theorem hasText_v (k : T) (l : List T) : hasText k (l.map .str) = decide (k ∈ l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, hasText, ih]
    by_cases h : a = k
    · subst h; simp
    · simp [h, Ne.symm h]
theorem fields_zero (d : Nat) (t : T) : ∃ r, fields d t = t.takeWhile (· ≠ d) :: r := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | cons c t ih =>
    obtain ⟨r, h⟩ := ih
    by_cases hc : c = d
    · exact ⟨fields d t, by simp [fields, hc]⟩
    · exact ⟨r, by simp [fields, hc, h, TextLibs.Url.consHead]⟩
/-- What stands before the first slash of the name of the agent -/
def product (u : T) : T := u.takeWhile (· ≠ 47)
def hit (u : T) (x : V) : Bool := match x with | .str a => a != [42] && hasSub (lower a) u | _ => false
theorem loop_hit (u : T) (l : List V) : loopR (γ := Unit ⊕ V) (fun _ x => if hit u x = true then .inr (.inr (.bool true)) else .inl ()) (fun st => .inl st) l () = if l.any (hit u) = true then .inr (.bool true) else .inl () := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : hit u a = true <;> simp only [loopR, List.any_cons, h, ih, ite_true, Bool.true_or, Bool.false_or, ite_false, Bool.false_eq_true]
/-- For no name at all: whether `*` is one of the agents -/
theorem entryNone_v (n : Nat) (e : Ent) (s : St) : entryAppliesTo Wen n (e.v, .none) s = (.ok (.bool (decide ([42] ∈ e.agents))), s) := by
  unfold entryAppliesTo Ent.v
  run2 [show cs "*" = [42] from rfl, hasText_v]
theorem entryApplies_v (n : Nat) (e : Ent) (u : T) (hn : e.agents.length < n) : Gives (entryAppliesTo Wen n (e.v, .str u)) (.bool (e.agents.any fun a => a != [42] && hasSub (lower a) (lower (product u)))) := fun s => by
  unfold entryAppliesTo Ent.v
  obtain ⟨r, hr⟩ := fields_zero 47 u
  have h1 : (itemV (.lst ((fields 47 u).map .str)) 0 : M1) = pure (.str (product u)) := by rw [hr]; rfl
  apply Exists.intro
  run2 [show cs "/" = [47] from rfl, show cs "*" = [42] from rfl, ↓h1, overE_x]
  rw [over_run (step := fun _ x => if hit (lower (product u)) x = true then .inr (.inr (.bool true)) else .inl ()) n _ _ rfl (by simpa using hn) _ _ _ (by
    intro b x hx s
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    unfold hit
    by_cases h1 : a = [42]
    · subst h1; run2 [bne, beq_self_eq_true, Bool.not_true, Bool.false_and]
    · have h3 : (a != [42]) = true := by simp [h1]
      by_cases h2 : hasSub (lower a) (lower (product u)) = true
      · run2 [h1, h2, h3, Bool.true_and]
      · rw [Bool.not_eq_true] at h2; run2 [h1, h2, h3, Bool.true_and])]
  rw [loop_hit, List.any_map]
  have : e.agents.any (hit (lower (product u)) ∘ V.str) = e.agents.any fun a => a != [42] && hasSub (lower a) (lower (product u)) := rfl
  rw [this]
  by_cases h : (e.agents.any fun a => a != [42] && hasSub (lower a) (lower (product u))) = true <;> simp only [h, ite_true] <;> rfl

/-! ### Passwords: the reduced form of a URL -/

section
variable (nf : T → T) (ip : T → Option Bool)
def spV (p : T × Option T) : V := .tup [.str p.1, optT p.2]
def rdT (n : String) (a : List V) : Option M1 := match n, a with
  | "urlsplit(_)", [.str u] => some (fieldsV (TextLibs.Url.urlsplit nf ip (.str u) (.str []) true false))
  | "_splitport(_)", [.str a] => some (pure (spV (TextLibs.Url.splitport a)))
  | "{_: _, _: _}", [.str a, x, .str b, y] => some (pure (.dct [(.str a, x), (.str b, y)]))
  | "_.get(_)", [.dct d, k] => some (pure ((getV k d).getD .none))
  | "'%s:%d' % (_, _)", [.str h, .int p] => some (pure (.str (h ++ 58 :: cs (toString p))))
  | "(_, *_)", [x, .tup l] => some (pure (.tup (x :: l)))
  | _, _ => none
table rdT
abbrev Wrd : World St V := vX (also (rdT nf ip) txt) cmps
def redT' (n : String) (a : List V) : Option M1 := match n, a with | "_.reduce_uri(_, _)", [s, u, d] => some (pmReduce (Wrd nf ip) (s, u, some d)) | _, _ => none
table redT'
abbrev Wrd2 : World St V := vX (also (redT' nf ip) (also (rdT nf ip) txt)) cmps
/-- The authority ends with a colon and a port of at least one digit. -/
def HasPort (a : T) : Prop := ∃ h p : T, a = h ++ 58 :: p ∧ p ≠ [] ∧ ∀ c ∈ p, 48 ≤ c ∧ c ≤ 57
/-- With the port `p` where there is none; a colon at the end is there already. -/
def withPort (a p : T) : T := match TextLibs.Url.splitport a with | (h, none) => h ++ 58 :: p | _ => a
def defPort (sch : T) : Option T := if sch = cs "http" then some (cs "80") else if sch = cs "https" then some (cs "443") else none
def schemeOf (u : T) : T := (TextLibs.Url.schemeWith (TextLibs.Url.splitPure u true).1 (some [])).getD []
theorem emptyD (t : T) : t.isEmpty = decide (t = []) := by cases t <;> rfl
theorem n80 : cs (toString (80 : Int)) = cs "80" := by decide
theorem n443 : cs (toString (443 : Int)) = cs "443" := by decide
theorem sch3 (t : T) : t = cs "http" ∨ t = cs "https" ∨ (t ≠ cs "http" ∧ t ≠ cs "https" ∧ cs "http" ≠ t ∧ cs "https" ≠ t) := by
  by_cases h : t = cs "http"
  · exact .inl h
  · by_cases h2 : t = cs "https"
    · exact .inr (.inl h2)
    · exact .inr (.inr ⟨h, h2, Ne.symm h, Ne.symm h2⟩)
theorem kHttp : (cs "http" = cs "https") = False := eq_false (by decide)
theorem kHttps : (cs "https" = cs "http") = False := eq_false (by decide)
/-- The authority and the path that are left of a URL; a text without an authority is one itself -/
def reduced (d : Bool) (u : T) : Red :=
  if netlocOf u = [] then (u, [47]) else
    (match d, defPort (schemeOf u) with | true, some p => withPort (netlocOf u) p | _, _ => netlocOf u, if pathOf u = [] then [47] else pathOf u)
theorem reduce_v (s : St) (o : V) (u : T) (d : Bool) : pmReduce (Wrd nf ip) (o, .str u, some (.bool d)) s = match refused nf ip u with
    | some e => (.error (excOf e), s) | none => (.ok (redV (reduced d u)), s) := by
  unfold pmReduce
  run [split_v]
  cases h : refused nf ip u with
  | some e => rfl
  | none =>
    run [TextLibs.Url.splitRes, List.map_cons, Int.reduceLE, Int.reduceToNat, List.getElem?_cons_succ, List.getElem?_cons_zero, fill_getD]
    rw [show cs "/" = [47] from rfl]
    have hs : (TextLibs.Url.schemeWith (TextLibs.Url.splitPure u true).1 (some [])).getD [] = schemeOf u := rfl
    have hn : (TextLibs.Url.splitPure u true).2.1.getD [] = netlocOf u := rfl
    have hp : (TextLibs.Url.splitPure u true).2.2.1 = pathOf u := rfl
    simp only [hs, hn, hp]
    unfold reduced redV
    by_cases h1 : netlocOf u = []
    · cases h3 : TextLibs.Url.splitport u with
      | mk a b => cases b <;> cases d <;> run2 [h1, List.isEmpty_nil, spV, h3, optT, itemsV]
    · unfold withPort defPort
      cases h3 : TextLibs.Url.splitport (netlocOf u) with
      | mk a b =>
        by_cases h4 : pathOf u = [] <;> cases b <;> cases d <;> rcases sch3 (schemeOf u) with h5 | h5 | ⟨h5, h6, h7, h8⟩
        all_goals first
          | (run2 [h1, h3, h4, h5, h6, h7, h8, emptyD, decide_true, decide_false, spV, optT, getV, n80, n443, kHttp, kHttps]; done)
          | (run2 [h1, h3, h4, h5, emptyD, decide_true, decide_false, spV, optT, getV, n80, n443, kHttp, kHttps]; done)
          | skip
theorem withPort_is (a p : T) : (HasPort a → withPort a p = a) ∧ (¬HasPort a → withPort a p = if a.getLast? = some 58 then a ++ p else a ++ 58 :: p) := by
  have dig : ∀ q : T, q.all TextLibs.Url.isAsciiDigit = true ↔ ∀ c ∈ q, 48 ≤ c ∧ c ≤ 57 := by
    intro q; simp [TextLibs.Url.isAsciiDigit]
  have col : ∀ q : T, (∀ c ∈ q, 48 ≤ c ∧ c ≤ 57) → 58 ∉ q := fun q h hc => by have := h 58 hc; omega
  unfold withPort TextLibs.Url.splitport
  constructor
  · rintro ⟨h, q, rfl, hq, hd⟩
    rw [TextLibs.Url.rpart_of 58 h q (col q hd)]
    have : q.isEmpty = false := by simp [hq]
    simp [(dig q).2 hd, this]
  · intro hn
    cases hr : TextLibs.Url.rpart 58 a with
    | mk x q =>
      cases x with
      | none =>
        obtain ⟨_, h2⟩ := TextLibs.Url.rpart_none hr
        have : a.getLast? ≠ some 58 := fun h => by obtain ⟨b, rfl⟩ := List.getLast?_eq_some_iff.1 h; exact h2 (by simp)
        simp [this]
      | some h =>
        obtain ⟨rfl, h2⟩ := TextLibs.Url.rpart_some hr
        dsimp only
        by_cases hq : q = []
        · subst hq; simp
        · have h3 : ¬q.all TextLibs.Url.isAsciiDigit = true := fun h4 => hn ⟨h, q, rfl, hq, (dig q).1 h4⟩
          rw [ite_eq_right h3]
          have : (h ++ 58 :: q).getLast? ≠ some 58 := fun h4 => by
            rw [List.getLast?_append, List.getLast?_cons] at h4
            cases h5 : q.getLast? with
            | none => exact hq (List.getLast?_eq_none_iff.1 h5)
            | some c =>
              rw [h5] at h4
              obtain ⟨b, rfl⟩ := List.getLast?_eq_some_iff.1 h5
              simp at h4; subst h4; simp at h2
          rw [ite_eq_right this]
/-- With the scheme before the two, None where there is none or no authority -/
def reducedS (d : Bool) (u : T) : Option T × Red := (if netlocOf u = [] ∨ schemeOf u = [] then none else some (schemeOf u), reduced d u)
theorem reduceScheme_v (s : St) (o : V) (u : T) (d : Bool) : pmReduceScheme (Wrd2 nf ip) (o, .str u, some (.bool d)) s = match refused nf ip u with
    | some e => (.error (excOf e), s) | none => (.ok (redS (reducedS d u)), s) := by
  have h7 := reduce_v nf ip s o u d
  unfold pmReduceScheme
  run [split_v]
  cases h : refused nf ip u with
  | some e => rfl
  | none =>
    rw [h] at h7
    run [TextLibs.Url.splitRes, List.map_cons, Int.reduceLE, Int.reduceToNat, List.getElem?_cons_succ, List.getElem?_cons_zero, fill_getD]
    have hs : (TextLibs.Url.schemeWith (TextLibs.Url.splitPure u true).1 (some [])).getD [] = schemeOf u := rfl
    have hn : (TextLibs.Url.splitPure u true).2.1.getD [] = netlocOf u := rfl
    simp only [hs, hn]
    unfold reducedS redS
    unfold redV at h7
    by_cases h1 : netlocOf u = [] <;> by_cases h2 : schemeOf u = [] <;> run2 [h1, h2, h7, emptyD, decide_true, decide_false, optT]
    all_goals simp
end
end PyLean.CoreLibs.ValMod.Web
