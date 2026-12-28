import PyLean.CoreLibs.ValMod.Robots

/-! Patterns of robots.txt on actual values: translate_pattern and merge_entries, Lib/urllib/robotparser.py:350-363 -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open Sm (Law law_of law_no law_gives ofE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### translate_pattern -/

/-- The characters before which `re.escape` puts a backslash, Lib/re/__init__.py (`_special_chars_map`) -/
def specials : T := cs "()[]{}?*+-|^$\\.&~# \t\n\r" ++ [11, 12]
def escRe (t : T) : T := t.flatMap fun c => if c ∈ specials then [92, c] else [c]
def intOf : V → Int | .int i => i | _ => 0
def strOf : V → T | .str t => t | _ => []
def escV : V → V | .str t => .str (escRe t) | v => v
/-- The number of a place in a list of `n` items; a negative one counts from the end -/
def place (n : Nat) (i : Int) : Nat := if 0 ≤ i then i.toNat else (n + i).toNat
def trT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.split(_)", [.str t, .str [c]] => some (pure (.lst ((TextLibs.Url.splitOn [c] t).map .str)))
  | "map(_, _)", [.name "re.escape", .lst l] => some (pure (.clo "map" [.lst (l.map escV)]))
  | "list(_)", [.clo "map" [.lst l]] => some (newCell l)
  | "len(_)", [c] => (cellOf c).map fun i s => (.ok (.int (s.cells.getD i []).length), s)
  | "range(_, _)", [.int a, .int b] => some (pure (.lst ((List.range' a.toNat (b - a).toNat).map fun i => .int (i : Nat))))
  | "_[_]", [c, .int k] => (cellOf c).map fun i s => (.ok ((s.cells.getD i []).getD (place (s.cells.getD i []).length k) .none), s)
  | "_[_] = _", [c, .int k, v] => (cellOf c).map fun i s => (.ok .none, { s with cells := s.cells.modify i fun l => l.set (place l.length k) v })
  | "f'(?>.*?{_})'", [.str t] => some (pure (.str (cs "(?>.*?" ++ t ++ cs ")")))
  | "f'.*{_}'", [.str t] => some (pure (.str (cs ".*" ++ t)))
  | "''.join(_)", [c] => (cellOf c).map fun i s => (.ok (.str ((s.cells.getD i []).flatMap strOf)), s)
  | _, _ => none
table trT
abbrev Wtr : World St V := vX (also trT txt) cmps
/-- The first place where the text `m` is found, and no other (an atomic group) -/
def lazyRe (m : T) : T := cs "(?>.*?" ++ escRe m ++ cs ")"
theorem cell_of (i : Nat) : cellOf (cellV i) = some i := by simp [cellOf, cellV]
theorem range_big (A : List (String × V)) (P : Cells) (l : List V) : ((also iterT (also trT txt) "iter(_)" [.lst l]).getD unmodelled) (⟨A, P⟩ : St) = (.ok (cellV P.length), ⟨A, P ++ [l]⟩) := rfl
theorem mod_last (P : Cells) (l : List V) (f : List V → List V) : (P ++ [l]).modify P.length f = P ++ [f l] := by
  induction P with
  | nil => rfl
  | cons a P ih => simp only [List.cons_append, List.length_cons, List.modify_succ_cons, ih]
theorem get_last (P : Cells) (l : List V) : (P ++ [l]).getD P.length [] = l := by simp [List.getD]
theorem get_lastc (P : Cells) (l : List V) (c : Cells) : (P ++ [l] ++ c).getD P.length [] = l := by simp [List.getD]
theorem mod_lastc (P : Cells) (l : List V) (c : Cells) (f : List V → List V) : (P ++ [l] ++ c).modify P.length f = P ++ [f l] ++ c := by
  induction P with
  | nil => rfl
  | cons a P ih => simp only [List.cons_append, List.length_cons, List.modify_succ_cons] at ih ⊢; rw [ih]
def wrapStep (k : Nat) (_ : Unit) (Q : Cells) (x : V) : (Unit ⊕ Unit) × Cells :=
  (.inl (), Q.modify k fun l => l.set (intOf x).toNat (.str (cs "(?>.*?" ++ strOf (l.getD (intOf x).toNat .none) ++ cs ")")))
theorem run_wrap (P : Cells) (z : V) : ∀ (m : List T) (d : List V), runP (wrapStep P.length) (fun st => st) ((List.range' d.length m.length).map fun i => .int (i : Nat)) () (P ++ [d ++ m.map (fun t => .str (escRe t)) ++ [z]]) =
    ((), P ++ [d ++ m.map (fun t => .str (lazyRe t)) ++ [z]]) := by
  intro m
  induction m with
  | nil => intro d; rfl
  | cons a m ih =>
    intro d
    have h1 := ih (d ++ [.str (lazyRe a)])
    rw [List.length_append] at h1
    rw [List.length_cons, List.range'_succ, List.map_cons, runP]
    unfold wrapStep at h1 ⊢
    dsimp only
    have h2 : (P ++ [d ++ (a :: m).map (fun t => V.str (escRe t)) ++ [z]]).modify P.length (fun l => l.set (intOf (.int (d.length : Nat))).toNat (.str (cs "(?>.*?" ++ strOf (l.getD (intOf (.int (d.length : Nat))).toNat .none) ++ cs ")"))) =
        P ++ [(d ++ [.str (lazyRe a)]) ++ m.map (fun t => .str (escRe t)) ++ [z]] := by
      rw [mod_last]; congr 2
      simp [intOf, strOf, lazyRe]
    rw [h2]
    refine h1.trans ?_
    simp
theorem split_parts (a z : T) (m : List T) (ha : 42 ∉ a) (hm : ∀ x ∈ m, 42 ∉ x) (hz : 42 ∉ z) : TextLibs.Url.splitOn [42] (a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z) = a :: (m ++ [z]) := by
  induction m generalizing a with
  | nil => rw [List.flatMap_nil, List.append_nil, TextLibs.Url.splitOn_one_prefix 42 a _ ha, TextLibs.Url.splitOn_one_none 42 z hz]; rfl
  | cons b m ih =>
    rw [List.flatMap_cons, show a ++ (42 :: b ++ m.flatMap fun x => 42 :: x) ++ 42 :: z = a ++ 42 :: (b ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z) by simp, TextLibs.Url.splitOn_one_prefix 42 a _ ha, ih b (hm b (by simp)) (fun x hx => hm x (by simp [hx]))]; rfl
theorem star_pre (a r : T) (ha : 42 ∉ a) : splitStar (a ++ r) = (a ++ (splitStar r).1, (splitStar r).2) := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have h1 : c ≠ 42 := by rintro rfl; exact ha (by simp)
    rw [List.cons_append, splitStar, ite_eq_right h1, ih (fun h => ha (by simp [h]))]; rfl
/-- The texts between the asterisks, as `Fits` sees them -/
theorem star_parts (a z : T) (m : List T) (ha : 42 ∉ a) (hm : ∀ x ∈ m, 42 ∉ x) (hz : 42 ∉ z) : splitStar (a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z) = (a, m ++ [z]) := by
  induction m generalizing a with
  | nil =>
    rw [List.flatMap_nil, List.append_nil, star_pre a _ ha, splitStar, ite_eq_left rfl]
    have := star_pre z [] hz
    rw [List.append_nil] at this; rw [this]; simp [splitStar]
  | cons b m ih =>
    rw [List.flatMap_cons, show a ++ (42 :: b ++ m.flatMap fun x => 42 :: x) ++ 42 :: z = a ++ 42 :: (b ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z) by simp, star_pre a _ ha, splitStar, ite_eq_left rfl, ih b (hm b (by simp)) (fun x hx => hm x (by simp [hx]))]; simp
theorem tr_split (t : T) (s : St) : Wtr.call "_.split(_)" [.str t, .str [42]] s = (.ok (.lst ((TextLibs.Url.splitOn [42] t).map .str)), s) := rfl
theorem tr_map (l : List V) (s : St) : Wtr.call "map(_, _)" [.name "re.escape", .lst l] s = (.ok (.clo "map" [.lst (l.map escV)]), s) := rfl
theorem tr_list (l : List V) (A P) : Wtr.call "list(_)" [.clo "map" [.lst l]] ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [l]⟩) := rfl
theorem tr_len (k : Nat) (s : St) : Wtr.call "len(_)" [cellV k] s = (.ok (.int (s.cells.getD k []).length), s) := rfl
theorem tr_sub (a b : Int) (s : St) : Wtr.call "_ - _" [.int a, .int b] s = (.ok (.int (a - b)), s) := rfl
theorem tr_range (a b : Int) (s : St) : Wtr.call "range(_, _)" [.int a, .int b] s = (.ok (.lst ((List.range' a.toNat (b - a).toNat).map fun i => .int (i : Nat))), s) := rfl
theorem tr_get (k : Nat) (i : Int) (s : St) : Wtr.call "_[_]" [cellV k, .int i] s = (.ok ((s.cells.getD k []).getD (place (s.cells.getD k []).length i) .none), s) := rfl
theorem tr_set (k : Nat) (i : Int) (v : V) (s : St) : Wtr.call "_[_] = _" [cellV k, .int i, v] s = (.ok .none, { s with cells := s.cells.modify k fun l => l.set (place l.length i) v }) := rfl
theorem tr_f1 (t : T) (s : St) : Wtr.call "f'(?>.*?{_})'" [.str t] s = (.ok (.str (cs "(?>.*?" ++ t ++ cs ")")), s) := rfl
theorem tr_f2 (t : T) (s : St) : Wtr.call "f'.*{_}'" [.str t] s = (.ok (.str (cs ".*" ++ t)), s) := rfl
theorem tr_join (k : Nat) (s : St) : Wtr.call "''.join(_)" [cellV k] s = (.ok (.str ((s.cells.getD k []).flatMap strOf)), s) := rfl
theorem tr_range' (k m : Nat) (n : Nat) (s : St) (h : List.range' (1 : Int).toNat (((n : Int) - 1) - 1).toNat = List.range' k m) : Wtr.call "range(_, _)" [.int 1, .int ((n : Int) - 1)] s = (.ok (.lst ((List.range' k m).map fun i => .int (i : Nat))), s) := by rw [← h]; rfl
theorem trans_run (n : Nat) (t : T) (P : Cells) (A : List (String × V)) (parts m : List T) (d : List V) (y : T) (hp : TextLibs.Url.splitOn [42] t = parts) (hn : parts.length ≤ n) (h0 : 0 < n)
    (h1 : parts.map (fun t => .str (escRe t)) = d ++ m.map (fun t => .str (escRe t)) ++ [.str y]) (h2 : d.length = 1 ∨ (d = [] ∧ m = [])) :
    ∃ c, rpTranslate Wtr n (.str t) ⟨A, P⟩ = (.ok (.str (d.flatMap strOf ++ m.flatMap lazyRe ++ cs ".*" ++ y)), ⟨A, P ++ c⟩) := by
  have hl : parts.length = d.length + m.length + 1 := by have := congrArg List.length h1; simp at this; omega
  have hr : (List.range' (1 : Int).toNat ((((parts.length : Nat) : Int) - 1) - 1).toNat) = List.range' d.length m.length := by
    rcases h2 with h2 | ⟨rfl, rfl⟩
    · rw [h2]; congr 1; omega
    · simp at hl; simp [hl]
  obtain ⟨c, hc⟩ := over_inv (l := also trT txt) (t := cmps) (g := []) (e := {}) n (.lst ((List.range' d.length m.length).map fun i => .int (i : Nat))) _ A (P ++ [d ++ m.map (fun t => .str (escRe t)) ++ [.str y]]) (range_big _ _ _) (by simp; omega) () (fun (st : Unit) i7 => do
      let i := i7
      let x12 ← Wtr.call "_[_]" [cellV P.length, i]
      let x13 ← Wtr.call "f'(?>.*?{_})'" [x12]
      do_ Wtr "_[_] = _" [cellV P.length, i, x13]
      return (.inl ())) (fun st => st) (wrapStep P.length)
      (fun xs _ Q => ∃ (l : List V), Q = P ++ [l] ∧ ∀ x ∈ xs, ∃ (i : Nat) (u : T), x = .int i ∧ d.length ≤ i ∧ l.getD i .none = .str u)
      ⟨_, rfl, by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        rw [List.mem_range'_1] at hi
        refine ⟨i, escRe (m[i - d.length]'(by omega)), rfl, hi.1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_append_right hi.1, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
        rfl⟩
      (by
        rintro ⟨⟩ x r Q ⟨l, rfl, h4⟩ hq
        obtain ⟨i, u, rfl, h5, h6⟩ := h4 x (by simp)
        unfold wrapStep
        simp only [mod_last, intOf, Int.toNat_natCast]
        refine ⟨by simp, fun b' _ => ⟨_, rfl, fun x hx => ?_⟩, fun r c => ⟨c, ?_⟩⟩
        · obtain ⟨j, v, rfl, h7, h8⟩ := h4 x (by simp [hx])
          refine ⟨j, if j = i then cs "(?>.*?" ++ u ++ cs ")" else v, rfl, h7, ?_⟩
          rw [List.getD_eq_getElem?_getD] at h6 h8 ⊢
          have hi : i < l.length := by apply Classical.byContradiction; intro h; rw [List.getElem?_eq_none (by omega)] at h6; cases h6
          rw [List.getElem?_set]
          by_cases h9 : j = i
          · subst h9; rw [ite_eq_left rfl, ite_eq_left hi, ite_eq_left rfl, List.getD_eq_getElem?_getD, h6]; rfl
          · rw [ite_eq_right (Ne.symm h9), ite_eq_right h9]; exact h8
        · have hp : place l.length (i : Int) = i := by unfold place; rw [ite_eq_left (by omega)]; rfl
          simp only [↓bind_run, ↓do_, tr_get, get_lastc, hp, h6, tr_f1, tr_set, mod_lastc, pure_run, strOf])
  rw [run_wrap] at hc
  have e1 : ((TextLibs.Url.splitOn [42] t).map V.str).map escV = d ++ m.map (fun t => .str (escRe t)) ++ [.str y] := by rw [hp, ← h1, List.map_map]; rfl
  have e2 : (((d ++ m.map (fun t => V.str (escRe t)) ++ [V.str y]).length : Nat) : Int) = (parts.length : Nat) := by rw [hl]; simp only [List.length_append, List.length_map, List.length_singleton]
  have e3 : ∀ m : List V, place (d ++ m ++ [V.str y]).length (-1) = (d ++ m).length := fun m => by unfold place; rw [ite_eq_right (by decide)]; simp only [List.length_append, List.length_singleton]; omega
  have e4 : (d ++ m.map (fun t => V.str (lazyRe t)) ++ [V.str y]).getD (d ++ m.map (fun t => V.str (lazyRe t))).length .none = .str y := by simp [List.getD]
  have e5 : (d ++ m.map (fun t => V.str (lazyRe t)) ++ [V.str y]).set (d ++ m.map (fun t => V.str (lazyRe t))).length (.str (cs ".*" ++ y)) = d ++ m.map (fun t => V.str (lazyRe t)) ++ [.str (cs ".*" ++ y)] := by simp
  refine ⟨[d ++ m.map (fun t => V.str (lazyRe t)) ++ [.str (cs ".*" ++ y)]] ++ c, ?_⟩
  unfold rpTranslate
  simp only [↓bind_run, ↓joined, x_s, x_int, x_glob, look, Option.getD_none, show cs "*" = [42] from rfl, tr_split, tr_map, tr_list, tr_len, tr_sub, tr_range' _ _ _ _ hr, e1, get_last, e2]
  rw [hc]
  simp only [↓bind_run, ↓do_, tr_get, get_lastc, e3, e4, tr_f2, tr_set, mod_lastc, e5, tr_join, pure_run]
  simp [strOf, List.flatMap_append, List.flatMap_map]
/-- The expression of a pattern: the texts between the asterisks, escaped; before each one but the first `.*?` in an atomic group, before the last one `.*` -/
theorem trans_none (n : Nat) (a : T) (ha : 42 ∉ a) (hn : 0 < n) : Gives (rpTranslate Wtr n (.str a)) (.str (cs ".*" ++ escRe a)) := fun ⟨A, P⟩ => by
  obtain ⟨c, h⟩ := trans_run n a P A [a] [] [] (escRe a) (TextLibs.Url.splitOn_one_none 42 a ha) (by simpa using Nat.succ_le_of_lt hn) hn (by simp) (.inr ⟨rfl, rfl⟩)
  exact ⟨c, by rw [h]; simp⟩
theorem trans_some (n : Nat) (a z : T) (m : List T) (ha : 42 ∉ a) (hm : ∀ x ∈ m, 42 ∉ x) (hz : 42 ∉ z) (hn : m.length + 2 ≤ n) :
    Gives (rpTranslate Wtr n (.str (a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z))) (.str (escRe a ++ m.flatMap lazyRe ++ cs ".*" ++ escRe z)) := fun ⟨A, P⟩ => by
  obtain ⟨c, h⟩ := trans_run n _ P A _ m [.str (escRe a)] (escRe z) (split_parts a z m ha hm hz) (by simp; omega) (by omega) (by simp) (.inl rfl)
  exact ⟨c, by rw [h]; simp [strOf]⟩
/-- `re.escape` can be undone: a backslash is dropped with the character after it kept, and every special character has one. -/
def unesc : T → T
  | 92 :: c :: r => c :: unesc r
  | c :: r => c :: unesc r
  | [] => []
theorem unesc_esc (t : T) : unesc (escRe t) = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    unfold escRe at ih ⊢
    rw [List.flatMap_cons]
    by_cases h : c ∈ specials
    · rw [ite_eq_left h]; simp only [List.cons_append, List.nil_append, unesc, ih]
    · rw [ite_eq_right h]
      have h1 : c ≠ 92 := by rintro rfl; exact h (by decide)
      rw [List.singleton_append, unesc]
      · rw [ih]
      · intro _ _ h2; exact absurd h2 h1

/-! ### merge_entries -/

def isStr (a : T) : V → Bool | .str b => a == b | _ => false
def strIn (l : List V) : V → Bool | .str a => l.any (isStr a) | _ => false
def meT (n : String) (a : List V) : Option M1 := match n, a with
  | "Entry()", [] => some (pure (.name "self"))
  | "set(_)", [.lst l] => some (pure (.obj "set" [("__contains__", .clo "in" [.lst l])]))
  | "filter(_, _)", [.clo "in" [.lst l], .lst m] => some (pure (.clo "filter" [.lst (m.filter (strIn l))]))
  | "list(_)", [.clo "filter" [.lst l]] => some (pure (.lst l))
  | "_ + _", [.lst a, .lst b] => some (pure (.lst (a ++ b)))
  | _, _ => none
table meT
abbrev Wme : World St V := vX (also meT txt) cmps
/-- The agents of `a` that `b` has too, the rules of both, and the delay and the rate of `b`, or of `a` where `b` has none -/
def both (a b : Ent) : Ent := { agents := a.agents.filter (· ∈ b.agents), rules := a.rules ++ b.rules, delay := if isNoneV b.delay = true then a.delay else b.delay, rate := if isNoneV b.rate = true then a.rate else b.rate }
/-- The object that the calls have made has the attributes of `e`. -/
def IsEnt (s : St) (e : Ent) : Prop := look "useragents" s.attrs = some (.lst (e.agents.map .str)) ∧ look "rulelines" s.attrs = some (.lst e.rules) ∧ look "delay" s.attrs = some e.delay ∧ look "req_rate" s.attrs = some e.rate
theorem strIn_v (l m : List T) : ((m.map V.str).filter (strIn (l.map .str))) = (m.filter (· ∈ l)).map .str := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro x _
  show ((l.map V.str).any (isStr x)) = _
  rw [List.any_map]
  by_cases h : x ∈ l
  · simp only [h, decide_true, List.any_eq_true]; exact ⟨x, h, by simp [isStr]⟩
  · simp only [h, decide_false, List.any_eq_false]; intro y hy h2; simp [isStr] at h2; exact h (h2 ▸ hy)
theorem merge_ents (s : St) (a b : Ent) : ∃ s', rpMerge Wme (a.v, b.v) s = (.ok (.name "self"), s') ∧ IsEnt s' (both a b) ∧ s'.cells = s.cells := by
  unfold rpMerge Ent.v
  run2 [strIn_v]
  cases h1 : isNoneV b.delay <;> cases h2 : isNoneV b.rate <;> refine ⟨_, rfl, ?_, rfl⟩ <;> simp [IsEnt, both, look, h1, h2]
end PyLean.CoreLibs.ValMod.Web
