import PyLean.TextLibs.Rt.Brace
import PyLean.TextLibs.Zg.Law
import PyLean.TextLibs.Zp.Spec

/-! `zipfile.Path.glob` (Lib/zipfile/_path/__init__.py:421-428) on actual names, with the bodies of the Translator and a matcher of the regular expressions that it makes -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Zgl

open PyLean PyLean.TextLibs.Zg PyLean.TextLibs.Zp PyLean.TextLibs.Rt.Bv
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run)
abbrev T := List Nat
local notation "cz" => PyLean.JsonMod.cs

/-! ### The regular expressions -/

/-- `x`, `[^/]`, `[^/]*`, `.*` where `.` is any character, `[/]?` and `\z` -/
inductive It | ch (c : Nat) | one | star | dots | slash | eos
deriving DecidableEq, Repr
def special (c : Nat) : Bool := (cz "()[]{}?*+-|^$\\.&~# \t\n\r" ++ [11, 12]).contains c
/-- How `re` reads a text of these items; `s`: inside of `(?s:` ... `)`. Other expressions are unknown. -/
def rxP : Bool → T → Option (List It)
  | _, [] => some []
  | s, c :: r =>
    if c = 92 then match r with
      | d :: r => if d = 122 then (rxP s r).map (.eos :: ·) else if special d = true then (rxP s r).map (.ch d :: ·) else none
      | [] => none
    else if c = 91 then match r with
      | 94 :: 47 :: 93 :: r => match r with
        | 42 :: r => (rxP s r).map (.star :: ·)
        | r => (rxP s r).map (.one :: ·)
      | 47 :: 93 :: 63 :: r => (rxP s r).map (.slash :: ·)
      | _ => none
    else if c = 46 then match r with
      | 42 :: r => if s = true then (rxP s r).map (.dots :: ·) else none
      | _ => none
    else if c = 40 then match r with
      | 63 :: 115 :: 58 :: r => if s = false then rxP true r else none
      | _ => none
    else if c = 41 then if s = true then rxP false r else none
    else if special c = true then none else (rxP s r).map (.ch c :: ·)
def It.m : It → Mch
  | .ch c => Bv.one (· == c)
  | .one => Bv.one notSl
  | .star => opt (many notSl)
  | .dots => opt (many fun _ => true)
  | .slash => opt (Bv.one (· == 47))
  | .eos => fun t => if t = [] then [[]] else []
def rxM (l : List It) : Mch := l.foldr (fun i m => sq i.m m) fun t => [t]
/-- `fullmatch` -/
def fullM (l : List It) (t : T) : Bool := (rxM l t).contains []

/-! ### What a pattern means -/

/-- A segment: `*` is any text without a slash, `?` one character that is no slash, and another character is itself. -/
inductive Wild : T → T → Prop
  | nil : Wild [] []
  | star {p x a} : (∀ c ∈ a, c ≠ 47) → Wild p x → Wild (42 :: p) (a ++ x)
  | any {c p x} : c ≠ 47 → Wild p x → Wild (63 :: p) (c :: x)
  | char {c p x} : c ≠ 42 → c ≠ 63 → Wild p x → Wild (c :: p) (c :: x)
/-- `**` alone is any text, and `*` alone is not empty. -/
def SegFits (s x : T) : Prop := s = cz "**" ∨ (s ≠ cz "**" ∧ Wild s x ∧ (s = cz "*" → x ≠ []))
/-- The segments one after another, with a slash between two -/
inductive Fits : List T → T → Prop
  | last {s x} : SegFits s x → Fits [s] x
  | more {s x r y} : r ≠ [] → SegFits s x → Fits r y → Fits (s :: r) (x ++ 47 :: y)
/-- The name is the path's own text and behind it a text that the pattern means, or this with a slash at the end. -/
def Means (at_ pat n : T) : Prop := ∃ x, Fits (segs pat) x ∧ (n = at_ ++ x ∨ n = at_ ++ x ++ [47])

/-! ### The body -/

/-- The bodies of the Translator with the separator / (Lib/zipfile/_path/glob.py) -/
def transZ (t : T) : Except PyExc T := match (translateP (w2 (t.length + 3)) (tr, .str t) ⟨[], [], []⟩).1 with
  | .ok (.str r) => .ok r
  | .error (.py e) => .error e
  | _ => .error (.named "unmodelled" "")
variable {O : Type}
/-- The steps outside: `re` and the Translator; `W` has the others, which `glob` does not take. The state has the expressions that were compiled. -/
def wG (W : PW (List (List It)) O) : PW (List (List It)) O := { W with
  escape := fun t => pure (escT t)
  trans := fun p t u => if p = [47] then (transZ t, u) else (.error (.named "unmodelled" ""), u)
  compile := fun t u => match rxP false t with | some r => (.ok u.length, u ++ [r]) | none => (.error (.named "unmodelled" ""), u)
  full := fun f n u => (.ok (fullM (u.getD f []) n), u) }
abbrev GlobFn := (O : Type) → PW (List (List It)) O → Pth → T → H (List (List It)) O (List Pth)
def glReal : GlobFn := fun _ W => glob (wG W)
/-- `path.glob(pattern)` for a pattern without `[` -/
def GlobLaw (f : GlobFn) : Prop := ∀ (O : Type) (W : PW (List (List It)) O) (p : Pth) (pat : T) (s : Zip O × List (List It)), 91 ∉ pat →
  let r := (f O W p pat s).1
  (pat = [] → r = .error (.valueError "Unacceptable pattern: ''")) ∧
  (pat ≠ [] → (∃ x ∈ segs pat, hasStars x = true ∧ x ≠ cz "**") → r = .error (.valueError "** must appear alone in a path segment")) ∧
  (pat ≠ [] → ¬(∃ x ∈ segs pat, hasStars x = true ∧ x ≠ cz "**") → ∃ g : T → Bool, (∀ n, g n = true ↔ Means p.at_ pat n) ∧ r = .ok (((seen s.1).filter g).map (Pth.mk p.cls)))
def GlobReal : Prop := GlobLaw glReal

/-! ### Reading the expressions back -/

theorem esc_read (s : Bool) (c : Nat) (r : T) : rxP s (escC c ++ r) = (rxP s r).map (.ch c :: ·) := by
  have h : escC c = if special c = true then [92, c] else [c] := rfl
  rw [h]
  by_cases hc : special c = true
  · rw [if_pos hc]
    have : c ≠ 122 := by rintro rfl; exact absurd hc (by decide)
    show rxP s (92 :: c :: r) = _
    rw [rxP, if_pos rfl, if_neg this, if_pos hc]
  · rw [if_neg hc]
    have h1 : c ≠ 92 := by rintro rfl; exact hc (by decide)
    have h2 : c ≠ 91 := by rintro rfl; exact hc (by decide)
    have h3 : c ≠ 46 := by rintro rfl; exact hc (by decide)
    have h4 : c ≠ 40 := by rintro rfl; exact hc (by decide)
    have h5 : c ≠ 41 := by rintro rfl; exact hc (by decide)
    show rxP s (c :: r) = _
    rw [rxP.eq_def]; dsimp only; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hc]
theorem escs_read (s : Bool) (r : T) : ∀ t : T, rxP s (escT t ++ r) = (rxP s r).map (t.map It.ch ++ ·)
  | [] => by simp [escT]
  | c :: t => by
    show rxP s (escC c ++ escT t ++ r) = _
    rw [List.append_assoc, esc_read, escs_read s r t, Option.map_map]; rfl
theorem star_read (s : Bool) (r : T) : rxP s (cz "[^/]*" ++ r) = (rxP s r).map (.star :: ·) := by
  show rxP s (91 :: 94 :: 47 :: 93 :: 42 :: r) = _
  rw [rxP]; rfl
theorem calm_hd (c : Nat) (r : T) (h1 : c ≠ 42) (h2 : c ≠ 63) : Calm (c :: r) := by
  intro u; constructor <;> intro e <;> injection e with e _
  · exact h1 e
  · exact h2 e
theorem one_read (s : Bool) (r : T) (h : Calm r) : rxP s (cz "[^/]" ++ r) = (rxP s r).map (.one :: ·) := by
  show rxP s (91 :: 94 :: 47 :: 93 :: r) = _
  rw [rxP.eq_def]; dsimp only; rw [if_neg (by decide), if_pos rfl]
  split
  · next r' e =>
    have e : r = r' := by simpa using e
    subst e
    split
    · next u => exact absurd rfl (h u).1
    · rfl
  · next e => simp at e
  · next h1 _ => exact absurd rfl (h1 r)
theorem dots_read (r : T) : rxP true (cz ".*" ++ r) = (rxP true r).map (.dots :: ·) := by
  show rxP true (46 :: 42 :: r) = _
  rw [rxP]; rfl
def charIt (c : Nat) : It := if c = 42 then .star else if c = 63 then .one else .ch c
def segIt (s : T) : List It := if s = cz "*" then [.one, .star] else if s = cz "**" then [.dots] else s.map charIt
theorem calm_char (c : Nat) (r : T) : Calm (charText c ++ r) := by
  unfold charText; split
  · exact calm_hd _ _ (by decide) (by decide)
  · split
    · exact calm_hd _ _ (by decide) (by decide)
    · exact calm_esc c r
theorem chars_read (r : T) (h : Calm r) : ∀ s : T, Calm (s.flatMap charText ++ r) ∧ rxP true (s.flatMap charText ++ r) = (rxP true r).map (s.map charIt ++ ·)
  | [] => ⟨h, by simp⟩
  | c :: s => by
    obtain ⟨h1, h2⟩ := chars_read r h s
    rw [List.flatMap_cons, List.append_assoc]
    refine ⟨calm_char _ _, ?_⟩
    have : rxP true (charText c ++ (s.flatMap charText ++ r)) = (rxP true (s.flatMap charText ++ r)).map (charIt c :: ·) := by
      unfold charText charIt; split
      · exact star_read _ _
      · split
        · exact one_read _ _ h1
        · exact esc_read _ _ _
    rw [this, h2, Option.map_map]; rfl
theorem seg_read (r : T) (h : Calm r) (s : T) : Calm (segText s ++ r) ∧ rxP true (segText s ++ r) = (rxP true r).map (segIt s ++ ·) := by
  unfold segText segIt
  split
  · next e =>
    refine ⟨calm_hd _ _ (by decide) (by decide), ?_⟩
    show rxP true (cz "[^/]" ++ (cz "[^/]*" ++ r)) = _
    rw [one_read true (cz "[^/]*" ++ r) (calm_hd 91 _ (by decide) (by decide)), star_read, Option.map_map]; rfl
  · next h1 =>
    split
    · next e => exact ⟨calm_hd _ _ (by decide) (by decide), dots_read r⟩
    · next h2 => exact chars_read r h s
def joinIt : List T → List It
  | [] => []
  | [s] => segIt s
  | s :: l => segIt s ++ .ch 47 :: joinIt l
theorem join_read (r : T) (h : Calm r) : ∀ l : List T, Calm (joinSl (l.map segText) ++ r) ∧ rxP true (joinSl (l.map segText) ++ r) = (rxP true r).map (joinIt l ++ ·)
  | [] => ⟨h, by simp [joinSl, joinIt]⟩
  | [s] => seg_read r h s
  | s :: s2 :: l => by
    obtain ⟨h1, h2⟩ := join_read r h (s2 :: l)
    have e : joinSl ((s :: s2 :: l).map segText) ++ r = segText s ++ (escC 47 ++ (joinSl ((s2 :: l).map segText) ++ r)) := by
      show (segText s ++ 47 :: joinSl ((s2 :: l).map segText)) ++ r = _
      rw [List.append_assoc]; rfl
    obtain ⟨h3, h4⟩ := seg_read _ (calm_esc 47 (joinSl ((s2 :: l).map segText) ++ r)) s
    rw [e]
    refine ⟨h3, ?_⟩
    rw [h4, esc_read, h2, Option.map_map, Option.map_map]
    congr 1; funext x; simp [joinIt]
theorem all_read (at_ pat : T) : rxP false (escT at_ ++ (cz "(?s:" ++ joinSl ((segs pat).map segText) ++ cz "[/]?)\\z")) = some (at_.map It.ch ++ (joinIt (segs pat) ++ [.slash]) ++ [.eos]) := by
  have h0 : ∀ r : T, rxP false (cz "(?s:" ++ r) = rxP true r := fun r => by show rxP false (40 :: 63 :: 115 :: 58 :: r) = _; rw [rxP]; rfl
  have h1 : rxP true (cz "[/]?)\\z") = some [.slash, .eos] := by decide +kernel
  have h2 : Calm (cz "[/]?)\\z") := calm_hd _ _ (by decide) (by decide)
  rw [escs_read, List.append_assoc, h0, (join_read _ h2 _).2, h1]; simp

/-! ### What they match -/

def It.l : It → Lang
  | .ch c => One (· == c)
  | .one => One notSl
  | .star => Opt (Many notSl)
  | .dots => Opt (Many fun _ => true)
  | .slash => Opt (One (· == 47))
  | .eos => fun _ => False
def Ls : List It → Lang
  | [] => fun x => x = []
  | i :: l => i.l ⬝ Ls l
theorem it_ok : ∀ i : It, i ≠ .eos → Acc i.m i.l
  | .ch c, _ => one_ok _
  | .one, _ => one_ok _
  | .star, _ => opt_ok (many_ok _)
  | .dots, _ => opt_ok (many_ok _)
  | .slash, _ => opt_ok (one_ok _)
  | .eos, h => absurd rfl h
theorem rx_iff : ∀ l : List It, (∀ i ∈ l, i ≠ .eos) → ∀ t, [] ∈ rxM (l ++ [.eos]) t ↔ Ls l t
  | [], _, t => by
    show [] ∈ sq (It.m .eos) (fun t => [t]) t ↔ t = []
    unfold sq It.m; dsimp only; split <;> simp_all
  | i :: l, h, t => step_ok (it_ok i (h i (by simp))) (rx_iff l fun j hj => h j (by simp [hj])) t
theorem ls_app : ∀ (a b : List It) (t : T), Ls (a ++ b) t ↔ (Ls a ⬝ Ls b) t
  | [], b, t => ⟨fun h => ⟨[], t, rfl, rfl, h⟩, by rintro ⟨x, y, rfl, rfl, h⟩; exact h⟩
  | i :: a, b, t => by
    constructor
    · rintro ⟨x, y, rfl, hx, hy⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := (ls_app a b y).1 hy
      exact ⟨x ++ u, v, by simp, ⟨x, u, rfl, hx, hu⟩, hv⟩
    · rintro ⟨_, v, rfl, ⟨x, u, rfl, hx, hu⟩, hv⟩
      exact ⟨x, u ++ v, by simp, hx, (ls_app a b _).2 ⟨u, v, rfl, hu, hv⟩⟩
theorem ls_ch : ∀ (a : T) (t : T), Ls (a.map It.ch) t ↔ t = a
  | [], t => Iff.rfl
  | c :: a, t => by
    constructor
    · rintro ⟨_, y, rfl, ⟨d, rfl, hd⟩, hy⟩; rw [(ls_ch a y).1 hy, beq_iff_eq.1 hd]; rfl
    · rintro rfl; exact ⟨[c], a, rfl, ⟨c, rfl, by simp⟩, (ls_ch a a).2 rfl⟩
theorem star_iff (a : T) : It.l .star a ↔ ∀ c ∈ a, c ≠ 47 := by
  constructor
  · rintro (rfl | ⟨_, h⟩); simp; intro c hc; simpa [notSl] using h c hc
  · intro h; by_cases e : a = []; exact .inl e; exact .inr ⟨e, fun c hc => by simpa [notSl] using h c hc⟩
theorem wild_iff : ∀ (s x : T), Ls (s.map charIt) x ↔ Wild s x
  | [], x => ⟨by rintro rfl; exact .nil, by rintro ⟨⟩; rfl⟩
  | c :: s, x => by
    have ih := wild_iff s
    show (It.l (charIt c) ⬝ Ls (s.map charIt)) x ↔ _
    unfold charIt; constructor
    · rintro ⟨a, y, rfl, ha, hy⟩
      have hy := (ih y).1 hy
      split at ha
      · next e => subst e; exact .star ((star_iff a).1 ha) hy
      · split at ha
        · next e => subst e; obtain ⟨d, rfl, hd⟩ := ha; exact .any (by simpa [notSl] using hd) hy
        · next h1 h2 => obtain ⟨d, rfl, hd⟩ := ha; rw [beq_iff_eq] at hd; subst hd; exact .char h1 h2 hy
    · intro h
      cases h with
      | star ha hy => rw [if_pos rfl]; exact ⟨_, _, rfl, (star_iff _).2 ha, (ih _).2 hy⟩
      | @any d _ y hd hy => rw [if_neg (by decide), if_pos rfl]; exact ⟨[d], y, rfl, ⟨d, rfl, by simpa [notSl] using hd⟩, (ih _).2 hy⟩
      | @char _ _ y h1 h2 hy => rw [if_neg h1, if_neg h2]; exact ⟨[c], y, rfl, ⟨c, rfl, by simp⟩, (ih _).2 hy⟩
theorem seg_iff (s x : T) : Ls (segIt s) x ↔ SegFits s x := by
  unfold segIt SegFits
  split
  · next e =>
    subst e
    have w : Wild (cz "*") x ↔ ∀ c ∈ x, c ≠ 47 := by
      constructor
      · intro h
        have h : Wild [42] x := h
        cases h with
        | star ha hy => cases hy; simpa using ha
        | char h1 _ _ => exact absurd rfl h1
      · intro h; have := Wild.star h .nil; rw [List.append_nil] at this; exact this
    rw [w]
    constructor
    · rintro ⟨_, y, rfl, ⟨d, rfl, hd⟩, z, _, rfl, hz, rfl⟩
      refine .inr ⟨by decide, ?_, fun _ => by simp⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simpa [notSl] using hd
      · exact (star_iff z).1 hz c (by simpa using hc)
    · rintro (h | ⟨_, h1, h2⟩)
      · exact absurd h (by decide)
      · obtain ⟨d, y, rfl⟩ := List.exists_cons_of_ne_nil (h2 rfl)
        exact ⟨[d], y, rfl, ⟨d, rfl, by simpa [notSl] using h1 d (by simp)⟩, y, [], by simp, (star_iff y).2 fun c hc => h1 c (by simp [hc]), rfl⟩
  · next h1 =>
    split
    · next e =>
      refine ⟨fun _ => .inl e, fun _ => ⟨x, [], by simp, ?_, rfl⟩⟩
      by_cases e : x = []; exact .inl e; exact .inr ⟨e, fun _ _ => rfl⟩
    · next h2 =>
      rw [wild_iff]
      exact ⟨fun h => .inr ⟨h2, h, fun e => absurd e h1⟩, by rintro (h | h); exact absurd h h2; exact h.2.1⟩
theorem join_iff : ∀ (l : List T) (x : T), l ≠ [] → (Ls (joinIt l) x ↔ Fits l x)
  | [s], x, _ => by
    show Ls (segIt s) x ↔ _
    rw [seg_iff]; exact ⟨.last, by rintro (h | ⟨h, _, _⟩); exact h; exact absurd rfl h⟩
  | s :: s2 :: l, x, _ => by
    have ih := fun y => join_iff (s2 :: l) y (by simp)
    show Ls (segIt s ++ .ch 47 :: joinIt (s2 :: l)) x ↔ _
    rw [ls_app]
    constructor
    · rintro ⟨a, _, rfl, ha, _, y, rfl, ⟨d, rfl, hd⟩, hy⟩
      rw [beq_iff_eq] at hd; subst hd
      exact .more (by simp) ((seg_iff _ _).1 ha) ((ih y).1 hy)
    · rintro (_ | ⟨_, ha, hy⟩)
      exact ⟨_, _, rfl, (seg_iff _ _).2 ha, [47], _, rfl, ⟨47, rfl, rfl⟩, (ih _).2 hy⟩
theorem no_eos (at_ pat : T) : ∀ i ∈ at_.map It.ch ++ (joinIt (segs pat) ++ [.slash]), i ≠ .eos := by
  have h1 : ∀ s : T, It.eos ∉ segIt s := by
    intro s; unfold segIt; split; decide; split; decide
    intro h; obtain ⟨c, _, h⟩ := List.mem_map.1 h; revert h; unfold charIt; split; simp; split <;> simp
  have h2 : ∀ l : List T, It.eos ∉ joinIt l := by
    intro l; induction l with
    | nil => simp [joinIt]
    | cons s l ih => cases l with
      | nil => exact h1 s
      | cons s2 l => simp only [joinIt, List.mem_append, List.mem_cons, not_or]; exact ⟨h1 s, by simp, ih⟩
  rintro i hi rfl
  simp at hi; exact h2 _ hi
theorem means_iff (at_ pat n : T) : fullM (at_.map It.ch ++ (joinIt (segs pat) ++ [.slash]) ++ [.eos]) n = true ↔ Means at_ pat n := by
  unfold fullM; rw [List.contains_iff_mem, rx_iff _ (no_eos at_ pat), ls_app]
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    rw [ls_ch] at ha; subst ha
    obtain ⟨x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := (ls_app _ _ _).1 hb
    refine ⟨x, (join_iff _ _ (segs_ne pat)).1 hx, ?_⟩
    rcases hy with rfl | ⟨d, rfl, hd⟩
    · left; simp
    · rw [beq_iff_eq] at hd; subst hd; right; simp
  · rintro ⟨x, hx, h⟩
    have hx := (join_iff _ _ (segs_ne pat)).2 hx
    rcases h with rfl | rfl
    · exact ⟨at_, x, rfl, (ls_ch _ _).2 rfl, (ls_app _ _ _).2 ⟨x, [], by simp, hx, [], [], rfl, .inl rfl, rfl⟩⟩
    · exact ⟨at_, x ++ [47], by simp, (ls_ch _ _).2 rfl, (ls_app _ _ _).2 ⟨x, [47], rfl, hx, [47], [], rfl, .inr ⟨47, rfl, rfl⟩, rfl⟩⟩

/-! ### The run -/

theorem trans_run (t : T) (h : 91 ∉ t) : transZ t = if ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cz "**" then .error (.valueError "** must appear alone in a path segment") else .ok (cz "(?s:" ++ joinSl ((segs t).map segText) ++ cz "[/]?)\\z") := by
  obtain ⟨s', _, e⟩ := globText_proven t (t.length + 3) ⟨[], [], []⟩ h (by omega)
  unfold transZ; rw [e]; dsimp only; by_cases c : ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cz "**"
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c]
theorem match_run (W : PW (List (List It)) O) (c f : Nat) (g : T → Bool) (u : List (List It)) (hg : ∀ n, fullM (u.getD f []) n = g n) : ∀ (l : List T) (z : Zip O),
    ∃ z', matching (wG W) c f l (z, u) = (.ok ((l.filter g).map (Pth.mk c)), z', u)
  | [], z => ⟨z, rfl⟩
  | n :: r, z => by
    have e : Wv.low ((wG W).full f n) (z, u) = (.ok (g n), z, u) := by rw [← hg]; rfl
    unfold matching; rw [bind_run, e]; dsimp only
    cases h : g n with
    | true =>
      obtain ⟨z', e2⟩ := match_run W c f g u hg r (made z)
      refine ⟨z', ?_⟩
      rw [if_pos rfl, bind_run, next_proven (wG W) c n]; dsimp only
      rw [bind_run, e2]; simp [h, pure_run]
    | false =>
      obtain ⟨z', e2⟩ := match_run W c f g u hg r z
      exact ⟨z', by rw [if_neg (by simp), e2]; simp [h]⟩
theorem globReal_proven : GlobReal := by
  intro O W p pat s h
  obtain ⟨z, u⟩ := s
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · intro hp hb
    show (glob (wG W) p pat (z, u)).1 = _
    unfold glob; rw [if_neg hp]
    have e : Wv.low ((wG W).trans [47] pat) (z, u) = (.error (.valueError "** must appear alone in a path segment"), z, u) := by
      show ((if [47] = [47] then (transZ pat, u) else _ : _ × _).1, _) = _
      rw [if_pos rfl, trans_run pat h, if_pos hb]; rfl
    rw [bind_run]; show ((_ : PyLean.TextLibs.Tb.M _ _) (z, u)).1 = _
    rw [bind_run, e]
  · intro hp hb
    refine ⟨fullM (p.at_.map It.ch ++ (joinIt (segs pat) ++ [.slash]) ++ [.eos]), means_iff _ _, ?_⟩
    show (glob (wG W) p pat (z, u)).1 = _
    unfold glob; rw [if_neg hp]
    have e : Wv.low ((wG W).trans [47] pat) (z, u) = (.ok (cz "(?s:" ++ joinSl ((segs pat).map segText) ++ cz "[/]?)\\z"), z, u) := by
      show ((if [47] = [47] then (transZ pat, u) else _ : _ × _).1, _) = _
      rw [if_pos rfl, trans_run pat h, if_neg hb]; rfl
    let R := p.at_.map It.ch ++ (joinIt (segs pat) ++ [.slash]) ++ [.eos]
    have e2 : Wv.low ((wG W).compile (escT p.at_ ++ (cz "(?s:" ++ joinSl ((segs pat).map segText) ++ cz "[/]?)\\z"))) (z, u) = (.ok u.length, z, u ++ [R]) := by
      have : (wG W).compile (escT p.at_ ++ (cz "(?s:" ++ joinSl ((segs pat).map segText) ++ cz "[/]?)\\z")) u = (.ok u.length, u ++ [R]) := by
        show (match rxP false (escT p.at_ ++ (cz "(?s:" ++ joinSl ((segs pat).map segText) ++ cz "[/]?)\\z")) with | some r => (.ok u.length, u ++ [r]) | none => (.error (.named "unmodelled" ""), u) : Except PyExc Nat × List (List It)) = _
        rw [all_read]
      unfold Wv.low; dsimp only; rw [this]
    rw [bind_run]; show ((_ : PyLean.TextLibs.Tb.M _ _) (z, u)).1 = _
    rw [bind_run, e]; dsimp only
    rw [bind_run, e2]; dsimp only
    rw [bind_run, names_run]; dsimp only
    obtain ⟨z', e3⟩ := match_run W p.cls u.length (fullM R) (u ++ [R]) (fun n => by simp) (seen z) (seenZ z)
    rw [e3]

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- Steps that `glob` does not take -/
def wN : PW (List (List It)) Nat where
  none := 0
  zinit _ _ := raise (.named "unmodelled" "")
  writestr _ := raise (.named "unmodelled" "")
  zopen _ _ _ := raise (.named "unmodelled" "")
  impl := []
  pypy := (0, 0, 0)
  textEnc _ _ := raise (.named "unmodelled" "")
  wrap _ _ _ _ := raise (.named "unmodelled" "")
  enter _ := raise (.named "unmodelled" "")
  read _ := raise (.named "unmodelled" "")
  exit _ := raise (.named "unmodelled" "")
  pure_ _ := raise (.named "unmodelled" "")
  plib _ := raise (.named "unmodelled" "")
  pjoin _ _ := raise (.named "unmodelled" "")
  pattr _ _ := raise (.named "unmodelled" "")
  pmatch _ _ := raise (.named "unmodelled" "")
  escape _ := raise (.named "unmodelled" "")
  trans _ _ := raise (.named "unmodelled" "")
  compile _ := raise (.named "unmodelled" "")
  full _ _ := raise (.named "unmodelled" "")
  relpath _ _ := raise (.named "unmodelled" "")
  hash _ _ := raise (.named "unmodelled" "")
  clsName _ := []
def zipOf (names : List T) : Zip Nat := { cls := .fast, mode := [114], files := names.map fun n => ⟨none, n, 0⟩ }
def ats (r : Except PyExc (List Pth)) : Option (List T) := match r with | .ok l => some (l.map (·.at_)) | .error _ => none
def runOf (f : GlobFn) (names : List T) (at_ pat : T) : Option (List T) := ats (f Nat wN ⟨0, at_⟩ pat (zipOf names, [])).1
/-- A law leaves one outcome. -/
theorem glob_at {f : GlobFn} (h : GlobLaw f) (names : List T) (at_ pat : T) (hp : 91 ∉ pat) : runOf f names at_ pat = runOf glReal names at_ pat := by
  obtain ⟨a1, a2, a3⟩ := h Nat wN ⟨0, at_⟩ pat (zipOf names, []) hp
  obtain ⟨b1, b2, b3⟩ := globReal_proven Nat wN ⟨0, at_⟩ pat (zipOf names, []) hp
  unfold runOf
  by_cases h1 : pat = []
  · rw [a1 h1, b1 h1]
  · by_cases h2 : ∃ x ∈ segs pat, hasStars x = true ∧ x ≠ cz "**"
    · rw [a2 h1 h2, b2 h1 h2]
    · obtain ⟨g, g1, g2⟩ := a3 h1 h2
      obtain ⟨g', g3, g4⟩ := b3 h1 h2
      have : g = g' := by funext n; rw [Bool.eq_iff_iff, g1, g3]
      rw [g2, g4, this]
/-- The expression is changed before it is used. -/
def glBad (c : List It → List It) : GlobFn := fun _ W p pat s => glob { wG W with full := fun f n u => (.ok (fullM (c (u.getD f [])) n), u) } p pat s
/-- A star that takes slashes; no slash at the end, so no directories; `*` that takes no character too; the pattern alone, from the root; no name for an empty pattern; only the names that the archive has itself, without the directories that they imply -/
theorem glob_wrong :
    ¬GlobLaw (glBad fun l => l.map fun i => if i = .star then .dots else i) ∧
    ¬GlobLaw (glBad fun l => l.filter (· ≠ .slash)) ∧
    ¬GlobLaw (glBad fun l => l.filter (· ≠ .one)) ∧
    ¬GlobLaw (fun O W p pat s => glReal O W ⟨p.cls, []⟩ pat s) ∧
    ¬GlobLaw (fun O W p pat s => if pat = [] then (.ok [], s) else glReal O W p pat s) ∧
    ¬GlobLaw (fun O W p pat s => glReal O W p pat ({ s.1 with cls := .zip }, s.2)) :=
  ⟨fun h => no (glob_at h [cz "a", cz "b/c"] [] (cz "*") (by decide)), fun h => no (glob_at h [cz "a", cz "b/"] [] (cz "*") (by decide)),
   fun h => no (glob_at h [cz "b/", cz "b/c"] (cz "b/") (cz "*") (by decide)), fun h => no (glob_at h [cz "a", cz "b/c"] (cz "b/") (cz "*") (by decide)),
   fun h => no (glob_at h [cz "a"] [] [] (by decide)), fun h => no (glob_at h [cz "b/c"] [] (cz "*") (by decide))⟩
end PyLean.TextLibs.Rt.Zgl
