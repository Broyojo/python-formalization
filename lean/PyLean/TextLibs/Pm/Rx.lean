import PyLean.TextLibs.Pm.Vers
import PyLean.TextLibs.ReEngine

/-! The regular expressions of Lib/platform.py, written as they stand. `ways` says what they mean: all the ways in which a pattern matches at the beginning of a text, in the order in which `re` tries them, each with what is left of the text and with its groups; `match` takes the first. `Rx.first` looks for this one by going back, as `re` does. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

inductive Rx where
  /-- One character of a class -/
  | cls (p : Nat → Bool)
  | nil
  | seq (a b : Rx)
  | alt (a b : Rx)
  /-- `[p]*`, as many as there are first -/
  | star (p : Nat → Bool)
  | grp (n : Nat) (r : Rx)
  /-- The text of the group n again -/
  | back (n : Nat)
  /-- `$`: the end, or before a newline that is last -/
  | eol
/-- The groups that have matched, the last one first -/
abbrev Gs := List (Nat × T)
def group (g : Gs) (n : Nat) : Option T := g.lookup n
/-- `[p]*` and `[p]+`: k characters of the class, for each k from the longest run down -/
def runWays (p : Nat → Bool) (t : T) (g : Gs) : List (T × Gs) := ((List.range ((t.takeWhile p).length + 1)).reverse).map fun k => (t.drop k, g)
def ways : Rx → T → Gs → List (T × Gs)
  | .cls p, t, g => match t with | c :: u => if p c = true then [(u, g)] else [] | [] => []
  | .nil, t, g => [(t, g)]
  | .seq a b, t, g => (ways a t g).flatMap fun x => ways b x.1 x.2
  | .alt a b, t, g => ways a t g ++ ways b t g
  | .star p, t, g => runWays p t g
  | .grp n r, t, g => (ways r t g).map fun x => (x.1, (n, t.take (t.length - x.1.length)) :: x.2)
  | .back n, t, g => match group g n with | some u => if u <+: t then [(t.drop u.length, g)] else [] | none => []
  | .eol, t, g => if t = [] ∨ t = [10] then [(t, g)] else []
/-- `re.compile(r).match(t)`: the first of the ways, or None -/
def Matched (r : Rx) (t : T) (o : Option Gs) : Prop := o = ((ways r t []).head?).map Prod.snd

/-- Take one more as long as the rest does not match, then go back. -/
def starFirst {α : Type} (p : Nat → Bool) (k : T → Option α) : T → Option α
  | [] => k []
  | c :: t => if p c = true then (starFirst p k t).or (k (c :: t)) else k (c :: t)
def Rx.first {α : Type} : Rx → T → Gs → (T → Gs → Option α) → Option α
  | .cls p, t, g, k => match t with | c :: u => if p c = true then k u g else none | [] => none
  | .nil, t, g, k => k t g
  | .seq a b, t, g, k => a.first t g fun t g => b.first t g k
  | .alt a b, t, g, k => (a.first t g k).or (b.first t g k)
  | .star p, t, g, k => starFirst p (k · g) t
  | .grp n r, t, g, k => r.first t g fun u g => k u ((n, t.take (t.length - u.length)) :: g)
  | .back n, t, g, k => match group g n with | some u => if u <+: t then k (t.drop u.length) g else none | none => none
  | .eol, t, g, k => if t = [] ∨ t = [10] then k t g else none
theorem findSome_flatMap {α β γ : Type} (f : α → List β) (k : β → Option γ) : ∀ l : List α, (l.flatMap f).findSome? k = l.findSome? fun x => (f x).findSome? k
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.findSome?_append, findSome_flatMap f k l, List.findSome?_cons]; cases (f a).findSome? k <;> rfl
theorem star_run {α : Type} (p : Nat → Bool) (g : Gs) (k : T → Gs → Option α) : ∀ t, starFirst p (k · g) t = (runWays p t g).findSome? fun x => k x.1 x.2
  | [] => by show _ = List.findSome? _ [([], g)]; rw [List.findSome?_cons]; cases h : k [] g <;> simp [starFirst, h]
  | c :: t => by
    unfold starFirst
    by_cases h : p c = true
    · rw [if_pos h, star_run p g k t]
      unfold runWays
      rw [List.takeWhile_cons, if_pos h, List.length_cons, List.range_succ_eq_map (n := (t.takeWhile p).length + 1), List.reverse_cons, List.map_append, List.findSome?_append, ← List.map_reverse, List.map_map]
      have e : List.map ((fun j => (List.drop j (c :: t), g)) ∘ Nat.succ) (List.range ((t.takeWhile p).length + 1)).reverse = List.map (fun j => (t.drop j, g)) (List.range ((t.takeWhile p).length + 1)).reverse := List.map_congr_left fun j _ => rfl
      rw [e]; congr 1
      rw [List.map_cons, List.map_nil, List.findSome?_cons]; cases h : k (c :: t) g <;> simp [h]
    · rw [if_neg h]; unfold runWays; rw [List.takeWhile_cons, if_neg h]
      show _ = List.findSome? _ [(c :: t, g)]; rw [List.findSome?_cons]; cases h : k (c :: t) g <;> simp [h]
theorem first_ways {α : Type} : ∀ (r : Rx) t g (k : T → Gs → Option α), r.first t g k = (ways r t g).findSome? fun x => k x.1 x.2
  | .cls p, t, g, k => by
    cases t with
    | nil => rfl
    | cons c u => unfold Rx.first ways; dsimp only; split <;> simp
  | .nil, t, g, k => by simp [Rx.first, ways]
  | .seq a b, t, g, k => by
    unfold Rx.first ways; rw [findSome_flatMap, first_ways a]; congr 1; funext x; exact first_ways b _ _ _
  | .alt a b, t, g, k => by unfold Rx.first ways; rw [List.findSome?_append, first_ways a, first_ways b]
  | .star p, t, g, k => star_run p g k t
  | .grp n r, t, g, k => by unfold Rx.first ways; rw [first_ways r, List.findSome?_map]; rfl
  | .back n, t, g, k => by unfold Rx.first ways; cases group g n with | none => rfl | some u => dsimp only; split <;> simp
  | .eol, t, g, k => by unfold Rx.first ways; split <;> simp
def Rx.match_ (r : Rx) (t : T) : Option Gs := r.first t [] fun _ g => some g
theorem matched_iff {r t o} : Matched r t o ↔ o = r.match_ t := by
  unfold Matched Rx.match_; rw [first_ways]
  have : ∀ l : List (T × Gs), (l.findSome? fun x => some x.2) = l.head?.map Prod.snd := fun l => by cases l <;> rfl
  rw [this]

/-! ### Parts of patterns -/
def Rx.plus (p : Nat → Bool) : Rx := .seq (.cls p) (.star p)
def Rx.opt (r : Rx) : Rx := .alt r .nil
def Rx.one (c : Nat) : Rx := .cls (· == c)
def Rx.text (t : String) : Rx := (cs t).foldr (fun c r => .seq (.one c) r) .nil
def Rx.all : List Rx → Rx | [] => .nil | [r] => r | r :: l => .seq r (Rx.all l)
/-- `.` -/
def dotC (c : Nat) : Bool := c != 10
/-- `\w` and `\s` of a text pattern without re.ASCII, and with it (wordB of Pm/Libc.lean) -/
def wordU (c : Nat) : Bool := Re.isWordUni c
def spaceA (c : Nat) : Bool := decide (9 ≤ c ∧ c ≤ 13) || c == 32
/-- `\d` of a text pattern -/
def digitU (c : Nat) : Bool := UnicodeObj.isDecimalDigit c
def noSubject (v : V) (s : S) : X := if (Dt.Ut.fltOf v).isSome = true then typeX (cs "expected string or bytes-like object, got 'float'") else noString v s
/-- What re.match(v) looks at: a text, or that of an instance of a subclass of str; bytes and other values are TypeErrors. -/
def subject (v : V) : M T := fun w s => (onSome (textIn v s) (fun t => return t) (if (rawOf v).isSome = true then raise bytesPattern else raise (noSubject v s)) : M T) w s
def Subject {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := OnSome (textIn v s) K (((rawOf v).isSome = true → y = (.error bytesPattern, s)) ∧ (¬(rawOf v).isSome = true → y = (.error (noSubject v s), s)))
theorem subject_iff {β : Type} {v w s} {y : R β} {K : T → Prop} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : Subject v s y K ↔ y = Then (subject v w s) k := by
  unfold subject; exact onSome_then h (by rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl)
/-- A group as groups() gives it: None when it has not matched. -/
def groupV (g : Gs) (n : Nat) : V := match group g n with | some t => .str t | none => .none
theorem all_eq {α : Type} {a : α} {P : α → Prop} : (∀ o, o = a → P o) ↔ P a := forall_eq
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
