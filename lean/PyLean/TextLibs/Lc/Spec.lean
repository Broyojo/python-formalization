import PyLean.TextLibs.Lc.Group

/-!
The functions of Lib/locale.py that ask something outside, each with a statement of its steps: which calls it makes, in which order, with what, and what it gives after each outcome. An exception of a
step is the outcome, unless the statement says otherwise. Each statement holds for only one function (`Only`).
-/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (lift lift_iff)

section
variable {U V α β : Type} (W : World U V)

/-- The next step -/
macro "nx" : tactic => `(tactic| refine then_congr fun _ _ => ?_)

/-- `a > b`, `a < b`, and the difference of the two -/
def CollSteps (a : V × V) (s : U) (R : Res U V) : Prop := Then (W.gt a.1 a.2 s) R fun x s => Then (W.lt a.1 a.2 s) R fun y s => R = W.sub x y s
theorem strcoll_only : Only (CollSteps W) fun a => strcoll W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold CollSteps strcoll; rw [then_bind]; nx; rw [then_bind]; nx; exact then_run
def XfrmSteps (a : V) (s : U) (R : Res U V) : Prop := Ret R a s
theorem strxfrm_only : Only (XfrmSteps (U := U)) (strxfrm (V := V)) := fun _ _ _ => Iff.rfl
/-- `_localeconv()`; then its dict, with the items of `_override_localeconv` if there are any. `lookup_update` says what such a dict has. -/
def ConvSteps (_ : Unit) (s : U) (R : Res U Dict) : Prop := Then (W.conv s) R fun d s => Then (W.over s) R fun o s => Ret R (if o = [] then d else d.update o) s
theorem localeconv_only : Only (ConvSteps W) fun _ => localeconv W := by
  intro a s R; rw [then_run]; unfold ConvSteps localeconv; rw [then_bind]; nx; rw [then_bind]; nx
  rename_i o _; by_cases h : o = []
  · simp only [h, ne_eq, not_true, if_false, if_true]; exact (then_pure _ _ _ _).symm
  · simp only [ne_eq, h, not_false_iff, if_true, if_false]; exact (then_pure _ _ _ _).symm
theorem lookup_filter (o : Dict) (k : T) : ∀ d : Dict, (d.filter fun p => (o.lookup p.1).isNone).lookup k = if (o.lookup k).isNone = true then d.lookup k else none
  | [] => by simp
  | (a, v) :: d => by
    have ih := lookup_filter o k d
    by_cases h : k = a
    · subst h
      by_cases ho : (o.lookup k).isNone = true
      · rw [List.filter_cons_of_pos (by simpa using ho), if_pos ho]; simp [List.lookup]
      · rw [List.filter_cons_of_neg (by simpa using ho), ih, if_neg ho]; simp [ho]
    · have hb : (k == a) = false := by simpa using h
      rw [show ((a, v) :: d).lookup k = d.lookup k by simp [List.lookup, hb]]
      by_cases ho : (o.lookup a).isNone = true
      · rw [List.filter_cons_of_pos (by simpa using ho)]; simp only [List.lookup, hb]; exact ih
      · rw [List.filter_cons_of_neg (by simpa using ho)]; exact ih
/-- An item that is overridden has the new value, and any other the old one. -/
theorem lookup_update (d o : Dict) (k : T) : (d.update o).lookup k = (o.lookup k).or (d.lookup k) := by
  unfold Dict.update; rw [List.lookup_append, lookup_filter]
  cases h : o.lookup k <;> simp

/-- An expression that changes nothing: its value, or its exception as the outcome -/
def Give (x : Py α) (s : U) (R : Res U β) (k : α → Prop) : Prop := (∀ e, x = .error e → R = (.error e, s)) ∧ ∀ a, x = .ok a → k a
theorem give_iff (x : Py α) (s : U) (R : Res U β) (k : α → U → Prop) : Then (lift x s) R k ↔ Give x s R fun a => k a s := lift_iff x s R k
theorem give_congr {x : Py α} {s : U} {R : Res U β} {k k' : α → Prop} (h : ∀ a, k a ↔ k' a) : Give x s R k ↔ Give x s R k' := by
  have : k = k' := by funext a; exact propext (h a)
  rw [this]
macro "st" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [then_bind, then_ite, then_pure, then_raise, give_iff, Ret, Err, $l,*])

/-- One call of `localeconv()`; the separator, then the grouping, KeyError for a key that is missing; then what `GroupSpec` says -/
def GroupSteps (n : Nat) (a : T × Bool) (s : U) (R : Res U (T × Int)) : Prop := Then (localeconv W s) R fun d s =>
  Give (d.str (if a.2 = true then "mon_thousands_sep" else "thousands_sep")) s R fun sep => Give (d.ints (if a.2 = true then "mon_grouping" else "grouping")) s R fun g =>
  R = (groupStr W.charMax n sep g a.1, s)
theorem group_only (n : Nat) : Only (GroupSteps W n) fun a => group W n a.1 a.2 := by
  intro a s R; rw [then_run]; unfold GroupSteps group; st []; nx; refine give_congr fun _ => give_congr fun _ => ?_
  exact (then_run (m := lift _)).trans (give_iff _ _ _ _)
/-- With a dot, only what is before the first dot is grouped, and every dot becomes the decimal point, which is asked for after that; without one, all is grouped, and nothing is asked for if there is
no grouping. If the groups have made it longer or there are none, `_strip_padding` takes as many spaces. -/
def LocSteps (n : Nat) (a : T × Bool × Bool) (s : U) (R : Res U T) : Prop :=
  let grouped (t : T) (s : U) (k : T × Int → U → Prop) : Prop := if a.2.1 = true then Then (group W n t a.2.2 s) R k else k (t, 0) s
  let done (t : T) (seps : Int) (s : U) : Prop := if seps = 0 then Ret R t s else R = (stripPadding t seps, s)
  ∀ p l, (46 ∈ a.1 ↔ l ≠ []) → join [46] (p :: l) = a.1 → (∀ t ∈ p :: l, 46 ∉ t) → grouped p s fun x s =>
    if l = [] then done x.1 x.2 s else Then (localeconv W s) R fun d s => Give (d.str (if a.2.2 = true then "mon_decimal_point" else "decimal_point")) s R fun dot => done (join dot (x.1 :: l)) x.2 s
theorem groupIf_iff (n : Nat) (t : T) (g m : Bool) (s : U) (R : Res U β) (k : T × Int → U → Prop) : Then (groupIf W n t g m s) R k ↔ if g = true then Then (group W n t m s) R k else k (t, 0) s := by
  unfold groupIf; st []
theorem stripIf_iff (t : T) (seps : Int) (s : U) (R : Res U T) : Then (stripIf t seps s) R (fun a s => R = (.ok a, s)) ↔ if seps = 0 then Ret R t s else R = (stripPadding t seps, s) := by
  unfold stripIf
  by_cases h : seps = 0
  · simp only [h, ne_eq, not_true, if_false, if_true]; exact then_pure _ _ _ _
  · simp only [ne_eq, h, not_false_iff, if_true, if_false]; exact (then_run (m := lift _)).symm
theorem localize__only (n : Nat) : Only (LocSteps W n) fun a => localize_ W n a.1 a.2.1 a.2.2 := by
  intro ⟨t, g, m⟩ s R
  have key : ∀ p l, (46 ∈ t ↔ l ≠ []) → join [46] (p :: l) = t → (∀ t ∈ p :: l, 46 ∉ t) → split 46 t = p :: l := fun p l _ h2 h3 => (split_proven 46 t _).2 ⟨h2, by simp, h3⟩
  obtain ⟨p, l, hs⟩ : ∃ p l, split 46 t = p :: l := by cases h : split 46 t with
    | nil => exact absurd h (split_ne _ _)
    | cons p l => exact ⟨p, l, rfl⟩
  obtain ⟨j1, _, j3⟩ := (split_proven 46 t _).1 hs
  have j0 : 46 ∈ t ↔ l ≠ [] := by
    constructor
    · rintro h rfl; rw [← j1] at h; exact j3 p (by simp) (by simpa [join] using h)
    · intro h; cases l with
      | nil => exact absurd rfl h
      | cons q l => rw [← j1]; simp [join]
  have only : LocSteps W n (t, g, m) s R ↔ _ := ⟨fun h => h p l j0 j1 j3, fun h p' l' a b c => by have := (key p' l' a b c).symm.trans hs; cases this; exact h⟩
  rw [only, then_run]; dsimp only
  unfold localize_
  by_cases h : 46 ∈ t
  · have hl := j0.1 h
    simp only [if_pos h, if_neg hl, hs, List.headD_cons, List.tail_cons]; st [groupIf_iff, stripIf_iff]
  · have hl : l = [] := Classical.not_not.1 fun h' => h (j0.2 h')
    subst hl
    have : p = t := by simpa [join] using j1
    subst this
    simp only [if_neg h, if_true]; st [groupIf_iff, stripIf_iff, if_true]
/-- `percent % value`, or `%` with the tuple of all if there are more; IndexError for an empty `percent`; a number (one of e E f F g G d i u) goes through `_localize`. -/
def FormatSteps (n : Nat) (a : T × V × Bool × Bool × List V) (s : U) (R : Res U T) : Prop :=
  Then (W.mod a.1 (if a.2.2.2.2 = [] then .one a.2.1 else .many (a.2.1 :: a.2.2.2.2)) s) R fun t s =>
    (a.1 = [] → Err R noIndex s) ∧ ∀ i c, a.1 = i ++ [c] → if c ∈ cs "eEfFgGdiu" then R = localize_ W n t a.2.2.1 a.2.2.2.1 s else Ret R t s
theorem last_iff (t : T) (s : U) (R : Res U β) (k : Nat → Prop) : Give (last t) s R k ↔ (t = [] → R = (.error noIndex, s)) ∧ ∀ i c, t = i ++ [c] → k c := by
  unfold last Give
  cases h : t.getLast? with
  | none => have := List.getLast?_eq_none_iff.1 h; subst this; simp
  | some c =>
    obtain ⟨i, rfl⟩ := List.getLast?_eq_some_iff.1 h
    simp only [Except.ok.injEq, reduceCtorEq, false_implies, implies_true, true_and, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
    exact ⟨fun h i' c' e => by obtain ⟨_, e⟩ := List.append_inj' e rfl; cases e; exact h c rfl, fun h a e => by cases e; exact h i c rfl⟩
theorem format_only (n : Nat) : Only (FormatSteps W n) fun a => format W n a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨p, v, g, m, l⟩ s R; rw [then_run]; unfold FormatSteps format; st [last_iff]
  have : (if l ≠ [] then Arg.many (v :: l) else .one v) = if l = [] then .one v else .many (v :: l) := by by_cases h : l = [] <;> simp [h]
  rw [this]; nx; refine and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ite_iff then_run Iff.rfl)
/-- `'%.12g'` and no grouping -/
def StrSteps (n : Nat) (v : V) (s : U) (R : Res U T) : Prop := Then (W.mod (cs "%.12g") (.one v) s) R fun t s => R = localize_ W n t false false s
theorem str_only (n : Nat) : Only (StrSteps W n) (str W n) := by
  intro v s R; unfold str; rw [← format_only W n (cs "%.12g", v, false, false, []) s R]; unfold FormatSteps StrSteps; dsimp only; rw [if_pos rfl]; nx
  refine ⟨fun h => ⟨fun h' => absurd h' (by decide), fun i c e => ?_⟩, fun h => ?_⟩
  · have : c = 103 := by have h2 : (cs "%.12g").getLast? = some 103 := by decide
                         rw [e] at h2; simpa using h2
    subst this; rw [if_pos (by decide)]; exact h
  · have := h.2 (cs "%.12") 103 (by decide); rw [if_pos (by decide)] at this; exact this

/-- For each directive in order: `%` for one that ends with `%`; else its text with the mapping, or with the next value and as many more as it has stars, or IndexError if there is none -/
def MapSteps (n : Nat) (v : V) (g m : Bool) : List Perc → U → Res U β → (List T → U → Prop) → Prop
  | [], s, _, k => k [] s
  | p :: r, s, R, k => if p.conv = 37 then MapSteps n v g m r s R fun l s => k (cs "%" :: l) s else Then (format W n p.text v g m [] s) R fun x s => MapSteps n v g m r s R fun l s => k (x :: l) s
def TupSteps (n : Nat) (g m : Bool) : List Perc → List V → U → Res U β → (List T → U → Prop) → Prop
  | [], _, s, _, k => k [] s
  | p :: r, vs, s, R, k => if p.conv = 37 then TupSteps n g m r vs s R fun l s => k (cs "%" :: l) s else match vs with
    | [] => Err R noItem s
    | v :: vs => Then (format W n p.text v g m (vs.take (p.mods.count 42)) s) R fun x s => TupSteps n g m r (vs.drop (p.mods.count 42)) s R fun l s => k (x :: l) s
theorem map_iff (n : Nat) (v : V) (g m : Bool) (R : Res U β) : ∀ (l : List Perc) (s : U) (k : List T → U → Prop), Then (fromMap W n v g m l s) R k ↔ MapSteps W n v g m l s R k
  | [], s, k => then_pure _ _ _ _
  | p :: r, s, k => by
    unfold fromMap MapSteps
    by_cases h : p.conv = 37
    · simp only [h, if_true]; st [map_iff n v g m R r]
    · simp only [h, if_false]; st [map_iff n v g m R r]
theorem tup_iff (n : Nat) (g m : Bool) (R : Res U β) : ∀ (l : List Perc) (vs : List V) (s : U) (k : List T → U → Prop), Then (fromTuple W n g m l vs s) R k ↔ TupSteps W n g m l vs s R k
  | [], vs, s, k => then_pure _ _ _ _
  | p :: r, vs, s, k => by
    unfold fromTuple TupSteps
    by_cases h : p.conv = 37
    · simp only [h, if_true]; st [tup_iff n g m R r]
    · simp only [h, if_false]
      cases vs with
      | nil => exact then_raise _ _ _ _
      | cons v vs => st [tup_iff n g m R r]
/-- For the pieces of `f` as `Scan` has them: the text for each directive, and then `%` once more, with `%s` for each directive in `f` and the tuple of these texts. Values that are left are not looked at. -/
def StringSteps (n : Nat) (a : T × Val V × Bool × Bool) (s : U) (R : Res U T) : Prop := ∀ l, Scan a.1 l →
  let k (x : List T) (s : U) : Prop := R = W.fill (newF l) x s
  match a.2.1 with
  | .map v => MapSteps W n v a.2.2.1 a.2.2.2 (percents l) s R k
  | .tup vs => TupSteps W n a.2.2.1 a.2.2.2 (percents l) vs s R k
  | .one v => TupSteps W n a.2.2.1 a.2.2.2 (percents l) [v] s R k
theorem formatString_only (n : Nat) : Only (StringSteps W n) fun a => formatString W n a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨f, v, g, m⟩ s R
  have h := (scan_proven f _).1 rfl
  have : StringSteps W n (f, v, g, m) s R ↔ _ := ⟨fun h' => h' _ h, fun h' l hl => by rw [← (scan_proven f l).2 hl]; exact h'⟩
  rw [this, then_run]; unfold formatString; dsimp only
  have e : ∀ x s, Then (W.fill (newF (pieces f)) x s) R (fun a s => R = (.ok a, s)) ↔ R = W.fill (newF (pieces f)) x s := fun _ _ => then_run.symm
  cases v <;> simp only [then_bind, map_iff, tup_iff, e]

/-- The call of `localeconv` comes first, then the digits, ValueError for 127, the number `abs(val)` with so many digits, and `_localize` of it with the monetary keys. With `symbol`: the symbol, whether it
comes first, and whether a space is between; the sign of `val` is asked for before each. For an international symbol behind the number, a last space goes, and IndexError comes for an empty one. Then the
place of the sign and the sign, for each of which the sign of `val` is asked for again; `signed` puts it, and all marks `<` and `>` go. -/
def CurrencySteps (n : Nat) (a : V × Bool × Bool × Bool) (s : U) (R : Res U T) : Prop :=
  let (val, symbol, grouping, inter) := a
  Then (localeconv W s) R fun d s => Give (d.int (if inter = true then "int_frac_digits" else "frac_digits")) s R fun digits =>
  if digits = 127 then Err R (.valueError "Currency formatting is not possible using the 'C' locale.") s else
  Then (W.fixed val digits s) R fun x s => Then (localize_ W n x grouping true s) R fun x s =>
  let rest (x : T) (s : U) : Prop := Then (W.neg val s) R fun b s => Give (d.int (if b = true then "n_sign_posn" else "p_sign_posn")) s R fun pos =>
    Then (W.neg val s) R fun b s => Give (d.str (if b = true then "negative_sign" else "positive_sign")) s R fun sign => Ret R (subst 62 [] (subst 60 [] (signed pos sign x))) s
  let x := cs "<" ++ x ++ cs ">"
  if symbol = true then
    Give (d.str (if inter = true then "int_curr_symbol" else "currency_symbol")) s R fun smb =>
    Then (W.neg val s) R fun b s => Give (d.int (if b = true then "n_cs_precedes" else "p_cs_precedes")) s R fun first =>
    Then (W.neg val s) R fun b s => Give (d.int (if b = true then "n_sep_by_space" else "p_sep_by_space")) s R fun sep =>
    let gap := if sep ≠ 0 then cs " " else []
    if first ≠ 0 then rest (smb ++ gap ++ x) s else Give (trimmed inter smb) s R fun smb => rest (x ++ gap ++ smb) s
  else rest x s
theorem currency_only (n : Nat) : Only (CurrencySteps W n) fun a => currency W n a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨v, sy, g, i⟩ s R; rw [then_run]; unfold CurrencySteps currency withSymbol; st []
/-- The separator is taken out if it is not empty, then each decimal point becomes a dot if it is not empty; one call of `localeconv` -/
def DelocSteps (t : T) (s : U) (R : Res U T) : Prop := Then (localeconv W s) R fun d s => Give (d.str "thousands_sep") s R fun ts =>
  let t := if ts = [] then t else replace ts [] t.length t
  Give (d.str "decimal_point") s R fun dd => Ret R (if dd = [] then t else replace dd (cs ".") t.length t) s
theorem delocalize_only : Only (DelocSteps W) (delocalize W) := by
  intro t s R; rw [then_run]; unfold DelocSteps delocalize; st [ne_eq, ite_not]
/-- `func` of what `delocalize` gives, and `int` of it -/
def AtofSteps (a : T × (T → M U V)) (s : U) (R : Res U V) : Prop := Then (delocalize W a.1 s) R fun t s => R = a.2 t s
theorem atof_only : Only (AtofSteps W) fun a => atof W a.1 a.2 := by intro a s R; rw [then_run]; unfold AtofSteps atof; rw [then_bind]; nx; exact then_run
def AtoiSteps (t : T) (s : U) (R : Res U V) : Prop := Then (delocalize W t s) R fun t s => R = W.int t s
theorem atoi_only : Only (AtoiSteps W) (atoi W) := by intro a s R; rw [then_run]; unfold AtoiSteps atoi; rw [then_bind]; nx; exact then_run
/-- `setlocale(LC_ALL, "")`; 123456789 with `%d` and grouping, and `atoi` of the text, are printed; then `str(3.14)` and `atof` of the text -/
def TestSteps (n : Nat) (_ : Unit) (s : U) (R : Res U Unit) : Prop := Then (setlocale W W.all (.str []) s) R fun _ s => Then (formatString W n (cs "%d") (.one W.n9) true false s) R fun t s =>
  Then (atoi W t s) R fun v s => Then (W.print [.inl t, .inl (cs "is"), .inr v] s) R fun _ s => Then (str W n W.pi s) R fun t s => Then (atof W t W.float s) R fun v s =>
  R = W.print [.inl t, .inl (cs "is"), .inr v] s
theorem test_only (n : Nat) : Only (TestSteps W n) fun _ => test W n := by
  intro a s R; rw [then_run]; unfold TestSteps test; st []; nx; nx; nx; nx; nx; nx; exact then_run
end
end PyLean.TextLibs.Lc
