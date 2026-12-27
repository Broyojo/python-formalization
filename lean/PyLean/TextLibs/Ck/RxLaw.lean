import PyLean.TextLibs.Ck.Rx

/-! `_CookiePattern.match` in one pass: `patMatch t = cookieMatch t` for every text. -/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod Rx

theorem between_app (a u : PStr) : between' (a ++ u) u = a := by simp [between']

theorem run_drop (p : Nat → Bool) (t : PStr) : t = t.takeWhile p ++ t.dropWhile p := (List.takeWhile_append_dropWhile).symm
theorem between_run (p : Nat → Bool) (t : PStr) : between' t (t.dropWhile p) = t.takeWhile p := by
  conv => lhs; arg 1; rw [run_drop p t]
  exact between_app _ _

theorem cls_cons (p : Nat → Bool) (a : Nat) (t : PStr) (c : Caps) (k : Cont) : first (.cls p) (a :: t) c k = if p a then k t c else none := rfl
theorem cls_nil (p : Nat → Bool) (c : Caps) (k : Cont) : first (.cls p) [] c k = none := rfl
theorem starGo_succ (m : PStr → Caps → Cont → Option (Caps × PStr)) (k : Cont) (n : Nat) (t : PStr) (c : Caps) :
    starGo m k (n + 1) t c = ((m t c fun u c => starGo m k n u c) <|> k t c) := rfl
theorem none_or {α : Type} (a : Option α) : (none <|> a) = a := rfl
theorem or_none {α : Type} (a : Option α) : (a <|> none) = a := by cases a <;> rfl
theorem some_or {α : Type} (x : α) (a : Option α) : (some x <|> a) = some x := rfl

/-- `[p]*` before something that cannot begin with a character of `p`: the longest run. -/
theorem star_run (p : Nat → Bool) (k : Cont) (h : ∀ a t c, p a = true → k (a :: t) c = none) : ∀ (n : Nat) (t : PStr) (c : Caps), t.length ≤ n →
    starGo (first (.cls p)) k n t c = k (t.dropWhile p) c
  | 0, [], c, _ => rfl
  | 0, _ :: _, c, hn => by simp at hn
  | n + 1, [], c, _ => rfl
  | n + 1, a :: t, c, hn => by
    rw [starGo_succ, cls_cons, List.dropWhile_cons]
    cases ha : p a with
    | true => simp only [ite_true]; rw [star_run p k h n t c (by simpa using hn), h a t c ha, or_none]
    | false => rfl

theorem ws_run (k : Cont) (h : ∀ a t c, isSp a = true → k (a :: t) c = none) (t : PStr) (c : Caps) : first ws t c k = k (t.dropWhile isSp) c :=
  star_run isSp k h _ t c (Nat.le_refl _)

theorem dropSp_head {t u : PStr} {a : Nat} (h : t.dropWhile isSp = a :: u) : isSp a = false := by
  have := List.head_dropWhile_not isSp (l := t) (by simp [h])
  simpa [h] using this

theorem drop_len (p : Nat → Bool) (t : PStr) : (t.dropWhile p).length ≤ t.length := (List.dropWhile_sublist p).length_le

/-! ### The end of a pair -/

def endRx : Rx := .alt (.seq (.cls isSp) ws) (.alt (one 59) .eos)

theorem star_done (n : Nat) (t : PStr) (c : Caps) (hn : t.length ≤ n) : starGo (first (.cls isSp)) done n t c = some (c, t.dropWhile isSp) := by
  induction n generalizing t with
  | zero => cases t with | nil => rfl | cons => simp at hn
  | succ n ih =>
    cases t with
    | nil => rfl
    | cons a t =>
      rw [starGo_succ, cls_cons, List.dropWhile_cons]
      cases ha : isSp a with
      | true => simp only [ite_true]; rw [ih t (by simpa using hn), some_or]
      | false => rfl

theorem end_sp (a : Nat) (t : PStr) (c : Caps) (h : isSp a = true) : first endRx (a :: t) c done = some (c, t.dropWhile isSp) := by
  have : first (.seq (.cls isSp) ws) (a :: t) c done = some (c, t.dropWhile isSp) := by
    show (if isSp a then first ws t c done else none) = _
    rw [h]; exact star_done _ t c (Nat.le_refl _)
  show (first (.seq (.cls isSp) ws) (a :: t) c done <|> _) = _
  rw [this, some_or]

theorem end_other (a : Nat) (t : PStr) (c : Caps) (h : isSp a = false) : first endRx (a :: t) c done = if a = 59 then some (c, t) else none := by
  have h1 : a ≠ 10 := by rintro rfl; simp [isSp] at h
  have h2 : first (.seq (.cls isSp) ws) (a :: t) c done = none := by
    show (if isSp a then first ws t c done else none) = _
    rw [h]; rfl
  have h3 : first .eos (a :: t) c done = none := by simp [first, h1]
  show (first (.seq (.cls isSp) ws) (a :: t) c done <|> (first (one 59) (a :: t) c done <|> first .eos (a :: t) c done)) = _
  rw [h2, h3, none_or, or_none]
  show (if (a == 59) = true then _ else _) = _
  simp only [beq_iff_eq]; rfl

/-- After at least one space. -/
def pastSp : PStr → PStr
  | 59 :: u => u
  | u => u

theorem pastSp_other {a : Nat} (t : PStr) (h : a ≠ 59) : pastSp (a :: t) = a :: t := by
  unfold pastSp; split
  · rename_i e; cases e; exact absurd rfl h
  · rfl

theorem tailEnd_nil : tailEnd [] = some [] := rfl
theorem tailEnd_sp (a : Nat) (t : PStr) (h : isSp a = true) : tailEnd (a :: t) = some (pastSp (t.dropWhile isSp)) := by
  unfold tailEnd
  rw [List.dropWhile_cons, h]
  simp only [ite_true]
  have := drop_len isSp t
  cases hd : t.dropWhile isSp with
  | nil => rfl
  | cons b u =>
    by_cases e : b = 59
    · subst e; rfl
    · rw [pastSp_other u e]
      rw [hd] at this
      split
      · rename_i h; cases h
      · rename_i h; cases h; exact absurd rfl e
      · rw [if_pos (by simp at this ⊢; omega)]
theorem tailEnd_other (a : Nat) (t : PStr) (h : isSp a = false) : tailEnd (a :: t) = if a = 59 then some t else none := by
  unfold tailEnd
  rw [List.dropWhile_cons, h]
  simp only [Bool.false_eq_true, ite_false]
  by_cases e : a = 59
  · subst e; rfl
  · simp only [e, ite_false]
    split
    · rename_i h; cases h
    · rename_i h; cases h; exact absurd rfl e
    · simp

theorem tail_go (n : Nat) : ∀ (t : PStr) (c : Caps), t.length ≤ n →
    starGo (first (.cls isSp)) (fun t c => first endRx t c done) n t c = (tailEnd t).map fun r => (c, r) := by
  induction n with
  | zero => intro t c hn; cases t with | nil => rfl | cons => simp at hn
  | succ n ih =>
    intro t c hn
    cases t with
    | nil => rfl
    | cons a t =>
      rw [starGo_succ, cls_cons]
      cases ha : isSp a with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [none_or, end_other a t c ha, tailEnd_other a t ha]; split <;> rfl
      | true =>
        simp only [ite_true]
        rw [ih t c (by simpa using hn), end_sp a t c ha, tailEnd_sp a t ha]
        cases t with
        | nil => rfl
        | cons b u =>
          rw [List.dropWhile_cons]
          cases hb : isSp b with
          | true => rw [tailEnd_sp b u hb]; rfl
          | false =>
            rw [tailEnd_other b u hb]
            by_cases e : b = 59
            · subst e; rfl
            · simp only [e, ite_false, Option.map_none, none_or, Bool.false_eq_true, pastSp_other u e, Option.map_some]

theorem tail_run (t : PStr) (c : Caps) : first tailRx t c done = (tailEnd t).map fun r => (c, r) := tail_go _ t c (Nat.le_refl _)

/-! ### Quoted strings -/

/-- The part of a pattern before a quote. -/
def bodyRx : Rx := .alt (.cls fun c => c != 92 && c != 34) (.seq (one 92) (.cls (· != 10)))

theorem quoted_go (k : Cont) : ∀ (n : Nat) (t : PStr) (c : Caps), t.length ≤ n →
    starGo (first bodyRx) (fun t c => first (one 34) t c k) n t c = (closing t).bind fun u => k u c
  | 0, [], c, _ => rfl
  | 0, _ :: _, c, hn => by simp at hn
  | n + 1, [], c, _ => rfl
  | n + 1, [a], c, _ => by
    have ih := quoted_go k n [] c (Nat.zero_le _)
    by_cases h1 : a = 34
    · subst h1; simp [starGo, first, bodyRx, one, closing]
    · by_cases h2 : a = 92
      · subst h2; simp [starGo, first, bodyRx, one, closing]
      · have ih : starGo (first bodyRx) (fun t c => first (one 34) t c k) n [] c = none := ih
        simp only [starGo, closing, h1, ite_false, Option.bind_none]
        simp [first, bodyRx, one, h1, h2, ← bodyRx.eq_1] at ih ⊢
        exact ih
  | n + 1, a :: d :: t, c, hn => by
    have hn' : (d :: t).length ≤ n := by simpa using hn
    by_cases h1 : a = 34
    · subst h1; simp [starGo, first, bodyRx, one, closing]
    · by_cases h2 : a = 92
      · subst h2
        have ih := quoted_go k n t c (by simp at hn' ⊢; omega)
        by_cases h3 : d = 10
        · subst h3; simp [starGo, first, bodyRx, one, closing]
        · simp only [closing, h3, ite_false, ite_true, show (92 : Nat) ≠ 34 by decide, ← ih]
          simp [starGo, first, bodyRx, one, h3]
      · have ih := quoted_go k n (d :: t) c hn'
        simp only [closing, h1, h2, ite_false, ← ih]
        simp [starGo, first, bodyRx, one, h1, h2]

theorem quoted_run (k : Cont) (v : PStr) (c : Caps) : first quotedRx v c k = match v with
    | 34 :: t => (closing t).bind fun u => k u c
    | _ => none := by
  cases v with
  | nil => rfl
  | cons a t =>
    by_cases h : a = 34
    · subst h
      have := quoted_go k t.length t c (Nat.le_refl _)
      simp only [quotedRx, first, one, beq_self_eq_true, ite_true] at this ⊢
      exact this
    · have : first quotedRx (a :: t) c k = none := by simp [quotedRx, first, one, h]
      rw [this]
      split
      · rename_i e; cases e; exact absurd rfl h
      · rfl

/-! ### A pattern without groups does not look at them -/

def plain : Rx → Bool
  | .seq a b | .alt a b => plain a && plain b
  | .star r | .opt r => plain r
  | .grpKey _ | .grpVal _ => false
  | _ => true

abbrev OM := Option (Caps × PStr)

theorem orElse_map (f : Caps × PStr → Caps × PStr) (a b : OM) : (a <|> b).map f = (a.map f <|> b.map f) := by cases a <;> rfl

theorem plain_map (f : Caps × PStr → Caps × PStr) (c c' : Caps) : ∀ (r : Rx) (t : PStr) (k k' : Cont), plain r = true →
    (∀ u, k u c = (k' u c').map f) → first r t c k = (first r t c' k').map f
  | .cls p, t, k, k', _, h => by cases t with | nil => rfl | cons a t => simp only [first]; split <;> simp [h]
  | .seq a b, t, k, k', hr, h => by
    simp only [plain, Bool.and_eq_true] at hr
    exact plain_map f c c' a t _ _ hr.1 fun u => plain_map f c c' b u _ _ hr.2 h
  | .alt a b, t, k, k', hr, h => by
    simp only [plain, Bool.and_eq_true] at hr
    simp only [first, plain_map f c c' a t _ _ hr.1 h, plain_map f c c' b t _ _ hr.2 h, orElse_map]
  | .opt r, t, k, k', hr, h => by
    simp only [first, plain_map f c c' r t _ _ hr h, h, orElse_map]
  | .star r, t, k, k', hr, h => by
    have go : ∀ (n : Nat) (t : PStr), starGo (first r) k n t c = (starGo (first r) k' n t c').map f := by
      intro n; induction n with
      | zero => intro t; exact h t
      | succ n ih => intro t; simp only [starGo, plain_map f c c' r t _ _ hr ih, h, orElse_map]
    exact go _ t
  | .lazyPlus p, t, k, k', _, h => by
    have go : ∀ t : PStr, lazyGo p k t c = (lazyGo p k' t c').map f := by
      intro t; induction t with
      | nil => rfl
      | cons a t ih => simp only [lazyGo, ih, h]; split
                       · rw [orElse_map]
                       · rfl
    exact go t
  | .upto p n, t, k, k', _, h => by
    have go : ∀ (n : Nat) (t : PStr), uptoGo p k n t c = (uptoGo p k' n t c').map f := by
      intro n; induction n with
      | zero => intro t; cases t <;> exact h _
      | succ n ih => intro t; cases t with
        | nil => exact h _
        | cons a t => simp only [uptoGo, ih, h, orElse_map]; split <;> rfl
    exact go n t
  | .eos, t, k, k', _, h => by simp only [first, h]; split <;> simp
  | .grpKey _, _, _, _, hr, _ => by simp [plain] at hr
  | .grpVal _, _, _, _, hr, _ => by simp [plain] at hr

/-! ### The value -/

theorem not_key_sp {a : Nat} (h : isSp a = true) : valCh a = false := by
  have : a = 32 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by simp [isSp] at h; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tail_val {a : Nat} (t : PStr) (h : valCh a = true) : tailEnd (a :: t) = none := by
  have h1 : isSp a = false := by cases e : isSp a with | false => rfl | true => rw [not_key_sp e] at h; cases h
  rw [tailEnd_other a t h1, if_neg]
  rintro rfl
  exact absurd h (by decide)

/-- The three ways of a value, followed by the end of the pair. -/
def valRest (w : PStr) (c : Caps) : OM :=
  first (.grpVal (.alt quotedRx (.alt dateRx (.star (.cls valCh))))) w c fun t c => first tailRx t c done

theorem date_plain : plain dateRx = true := by decide +kernel

theorem quoted_val (w : PStr) (c : Caps) : first quotedRx w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done) =
    (quotedAt w).map fun (x : PStr × PStr) => (({ c with val := some x.1 } : Caps), x.2) := by
  rw [quoted_run]
  unfold quotedAt
  cases w with
  | nil => rfl
  | cons a t =>
    by_cases h : a = 34
    · subst h
      show (closing t).bind _ = ((closing t).bind _).map _
      cases closing t with
      | none => rfl
      | some u => simp only [Option.bind_some, tail_run]; cases tailEnd u <;> rfl
    · split
      · rename_i e; cases e; exact absurd rfl h
      · split
        · rename_i e; cases e; exact absurd rfl h
        · rfl

theorem valRest_eq (w : PStr) (c : Caps) : valRest w c = (valueAt w).map fun x => ({ c with val := some x.1 }, x.2) := by
  have h1 : ∀ (u : PStr) (c : Caps), first tailRx u { c with val := some (between' w u) } done =
      (tailEnd u).map fun r => ({ c with val := some (between' w u) }, r) := fun u c => tail_run u _
  have h2 : first (.star (.cls valCh)) w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done) =
      first tailRx (w.dropWhile valCh) { c with val := some (between' w (w.dropWhile valCh)) } done :=
    star_run valCh _ (fun a t c ha => by rw [tail_run, tail_val t ha]; rfl) _ w c (Nat.le_refl _)
  unfold valueAt dateAt
  show (first quotedRx w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done) <|>
    (first dateRx w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done) <|>
      first (.star (.cls valCh)) w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done))) = _
  rw [quoted_val, h2]
  rw [show first dateRx w c (fun u (c : Caps) => first tailRx u { c with val := some (between' w u) } done) = _ from
    plain_map (fun x => ({ c with val := x.1.val }, x.2)) c {} dateRx w _ (fun u _ => (tailEnd u).map fun r => ({ val := some (between' w u) }, r)) date_plain
      (fun u => by simp only [tail_run]; cases tailEnd u <;> rfl)]
  have hv : ∀ x, first dateRx w {} (fun u _ => (tailEnd u).map fun r => (({ val := some (between' w u) } : Caps), r)) = some x → x.1.val ≠ none := by
    intro x hx
    have := plain_map (fun x => ({ x.1 with val := some (x.1.val.getD []) }, x.2)) {} {} dateRx w
      (fun u _ => (tailEnd u).map fun r => (({ val := some (between' w u) } : Caps), r)) (fun u _ => (tailEnd u).map fun r => ({ val := some (between' w u) }, r))
      date_plain (fun u => by cases tailEnd u <;> rfl)
    rw [hx] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]; simp
  simp only [tail_run, between_run]
  generalize first dateRx w {} (fun u _ => (tailEnd u).map fun r => (({ val := some (between' w u) } : Caps), r)) = D at hv ⊢
  generalize quotedAt w = Q
  rcases Q with _ | q
  · rcases D with _ | ⟨⟨dk, _ | dv⟩, dr⟩
    · cases tailEnd (w.dropWhile valCh) <;> rfl
    · exact absurd rfl (hv _ rfl)
    · rfl
  · rfl

/-- Before a value every number of spaces is tried: all of them, else all but one, with the empty value. -/
theorem sp_val (n : Nat) : ∀ (w : PStr) (c : Caps), w.length ≤ n → starGo (first (.cls isSp)) valRest n w c =
    (valueAt (w.dropWhile isSp) <|> if (w.dropWhile isSp).length < w.length then some ([], w.dropWhile isSp) else none).map
      fun (x : PStr × PStr) => ({ c with val := some x.1 }, x.2) := by
  induction n with
  | zero => intro w c hn; cases w with | nil => simp [starGo, valRest_eq] | cons => simp at hn
  | succ n ih =>
    intro w c hn
    cases w with
    | nil => simp [starGo, first, valRest_eq]
    | cons a w =>
      cases ha : isSp a with
      | false => simp [starGo, first, ha, List.dropWhile_cons, valRest_eq]
      | true =>
        have hl := drop_len isSp w
        have hlt : (w.dropWhile isSp).length < (a :: w).length := by simp; omega
        rw [starGo_succ, cls_cons, ha, List.dropWhile_cons, ha]
        simp only [ite_true]
        rw [ih w c (by simpa using hn), if_pos hlt]
        cases hv : valueAt (w.dropWhile isSp) with
        | some x => rfl
        | none =>
          rw [none_or, none_or]
          by_cases h : (w.dropWhile isSp).length < w.length
          · simp only [h, ite_true]; rfl
          · rw [if_neg h, Option.map_none, none_or]
            have hw : w.dropWhile isSp = w := by
              refine (List.dropWhile_sublist isSp).eq_of_length ?_
              omega
            rw [hw] at hv ⊢
            -- the last space is left for the end of the pair
            have hq : valueAt (a :: w) = some ([], w) := by
              have hne : w ≠ [] := by
                rintro rfl; revert hv; decide +kernel
              obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hne
              have hb : isSp b = false := dropSp_head hw
              have h59 : b ≠ 59 := by
                rintro rfl
                have h0 : valCh 59 = false := by decide
                rw [show valueAt (59 :: u) = (none <|> (dateAt (59 :: u) <|> (tailEnd ((59 :: u).dropWhile valCh)).map fun r => ((59 :: u).takeWhile valCh, r))) from rfl,
                  List.dropWhile_cons, h0] at hv
                simp only [Bool.false_eq_true, ite_false, tailEnd_other 59 u hb, ite_true, Option.map_some, none_or] at hv
                revert hv
                generalize dateAt (59 :: u) = D
                cases D <;> intro hv <;> cases hv
              have h34 : a ≠ 34 := by rintro rfl; simp [isSp] at ha
              have hda : dateAt (a :: b :: u) = none := by
                have hwd : isWord a = false := by
                  have := not_key_sp ha
                  simp only [valCh, keyCh, Bool.or_eq_false_iff] at this; exact this.1.1.1
                simp [dateAt, dateRx, seqs, rep, first, hwd, List.replicate]
              have hqa : quotedAt (a :: b :: u) = none := by
                unfold quotedAt; split
                · rename_i e; cases e; exact absurd rfl h34
                · rfl
              unfold valueAt
              rw [hda, hqa, List.dropWhile_cons, List.takeWhile_cons, not_key_sp ha]
              simp only [Bool.false_eq_true, ite_false, none_or, tailEnd_sp a (b :: u) ha, hw, pastSp_other u h59, Option.map_some]
            rw [valRest_eq, hq]

/-! ### The whole pattern -/

theorem value_run (u : PStr) (c : Caps) : (first valueRx u c fun t c => first tailRx t c done) = (eqAt u).map fun x => ({ c with val := some x.1 }, x.2) := by
  have h : ∀ a t c, isSp a = true → (fun t c => first (one 61) t c fun t c => first ws t c valRest) (a :: t) c = none := by
    intro a t c ha
    have : a ≠ 61 := by rintro rfl; simp [isSp] at ha
    simp [first, one, this]
  refine (ws_run (fun t c => first (one 61) t c fun t c => first ws t c valRest) h u c).trans ?_
  unfold eqAt
  cases hd : u.dropWhile isSp with
  | nil => rfl
  | cons a w =>
    by_cases ha : a = 61
    · subst ha
      simp only [one, first, beq_self_eq_true, ite_true]
      exact sp_val _ w c (Nat.le_refl _)
    · simp only [one, first, beq_iff_eq, ha, ite_false]
      split
      · rename_i e; cases e; exact absurd rfl ha
      · rfl

theorem key_go (t0 : PStr) : ∀ (t key : PStr), t0 = key ++ t →
    lazyGo keyCh (fun u c => first (.seq (.opt valueRx) tailRx) u { c with key := some (between' t0 u) } done) t {} = keyFrom key t
  | [], _, _ => rfl
  | a :: t, key, h => by
    simp only [lazyGo, keyFrom]
    split
    · have e : t0 = (key ++ [a]) ++ t := by simp [h]
      have ih := key_go t0 t (key ++ [a]) e
      have eb : between' t0 t = key ++ [a] := by rw [e]; exact between_app _ _
      rw [ih, eb]
      simp only [first]
      rw [value_run, tail_run]
      cases eqAt t with
      | some x => rfl
      | none => cases tailEnd t <;> rfl
    · rfl

theorem patMatch_eq (t : PStr) : patMatch t = cookieMatch t := by
  unfold patMatch cookieRx cookieMatch
  have h : ∀ a t c, isSp a = true → (fun t c => first (.seq (.grpKey (.lazyPlus keyCh)) (.seq (.opt valueRx) tailRx)) t c done) (a :: t) c = none := by
    intro a t c ha
    have : keyCh a = false := by
      have := not_key_sp ha
      simp only [valCh, Bool.or_eq_false_iff] at this; exact this.1.1
    simp [first, lazyGo, this]
  exact (ws_run (fun t c => first (.seq (.grpKey (.lazyPlus keyCh)) (.seq (.opt valueRx) tailRx)) t c done) h t {}).trans (key_go _ _ [] rfl)

end PyLean.TextLibs.Ck
