import PyLean.TextLibs.Em.DateRun

/-! The date functions on every text, on dates in the format of RFC 5322, and `quote` against a reader of quoted strings. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### No exception -/

/-- For every text, `_parsedate_tz` gives None or a list of ten items, `parsedate_tz` None or a tuple of ten and `parsedate` None or a tuple of nine; the
first nine are ints and the same in all three, and the tenth is None or an int, and in `parsedate_tz` 0 for None. None of them raises. -/
def DateTotal : Prop := ∀ (t : PStr) (s : St),
  (∃ s1 s2 s3, parsedateTzP dtQ0 (.str t) s = (.ok .none, s1) ∧ parsedateTz1P dtQ1 (.str t) s = (.ok .none, s2) ∧ parsedateP dtQ (.str t) s = (.ok .none, s3)) ∨
  ∃ (y m d hh mm ss : Int) (o : Option Int) (s1 s2 s3 : St),
    let f : List V := [.int y, .int m, .int d, .int hh, .int mm, .int ss, .int 0, .int 1, .int (-1)]
    parsedateTzP dtQ0 (.str t) s = (.ok (.list (.chain (f ++ [match o with | none => .none | some i => .int i]))), s1) ∧
    parsedateTz1P dtQ1 (.str t) s = (.ok (.tup (.chain (f ++ [.int (o.getD 0)]))), s2) ∧
    parsedateP dtQ (.str t) s = (.ok (.tup (.chain f)), s3)

theorem dateTotal_proven : DateTotal := by
  intro t s
  obtain ⟨v1, s1, e1, h1⟩ := r_date t s
  obtain ⟨v2, s2, e2, h2⟩ := r_date1 t s
  obtain ⟨v3, s3, e3, h3⟩ := r_date9 t s
  subst h1 h2 h3
  cases h : dateT t with
  | none => rw [h] at e1 e2 e3; exact .inl ⟨s1, s2, s3, e1, e2, e3⟩
  | some d =>
    rw [h] at e1 e2 e3
    obtain ⟨y, m, d, hh, mm, ss, o⟩ := d
    exact .inr ⟨y, m, d, hh, mm, ss, o, s1, s2, s3, by cases o <;> exact e1, by cases o <;> exact e2, e3⟩

/-! ### Dates as RFC 5322, section 3.3, writes them -/

/-- `n` with `w` digits. -/
def dig : Nat → Nat → PStr
  | 0, _ => []
  | w + 1, n => dig w (n / 10) ++ [48 + n % 10]
def monthAbbr : List PStr := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map cs
def dayAbbr : List PStr := ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"].map cs

/-- The zones: `+hhmm` and `-hhmm`, with the seconds east of UTC, where `-0000` says that the zone is not known; and the names of section 4.3. -/
inductive Zone : PStr → Option Int → Prop where
  | plus (h m : Nat) : h < 100 → m < 60 → Zone (43 :: (dig 2 h ++ dig 2 m)) (some (3600 * h + 60 * m))
  | minus (h m : Nat) : h < 100 → m < 60 → 0 < h + m → Zone (45 :: (dig 2 h ++ dig 2 m)) (some (-(3600 * h + 60 * m)))
  | unknown : Zone (cs "-0000") none
  | name (n : String) (h : Int) : (n, h) ∈ [("UT", 0), ("GMT", 0), ("EST", -5), ("EDT", -4), ("CST", -6), ("CDT", -5), ("MST", -7), ("MDT", -6), ("PST", -8), ("PDT", -7)] →
      Zone (cs n) (some (3600 * h))

/-- For every date `[Day ", "] d(d) Mon yyyy hh:mm[:ss] zone`, with one blank between the parts: `_parsedate_tz` gives
`[yyyy, month, day, hh, mm, ss, 0, 1, -1, offset]`, the seconds being 0 where there are none, and an offset None only for `-0000`. -/
def DateLaw : Prop := ∀ (w : Option (Fin 7)) (d : Nat) (short : Bool) (m : Fin 12) (y hh mm : Nat) (ss : Option Nat) (z : PStr) (o : Option Int) (s : St),
  d < 100 → (short = true → d < 10) → 100 ≤ y → y < 10000 → hh < 100 → mm < 100 → (∀ x, ss = some x → x < 100) → Zone z o →
  let text := (match w with | none => [] | some i => dayAbbr.getD i [] ++ cs ", ") ++ (if short then dig 1 d else dig 2 d) ++ [32] ++ monthAbbr.getD m [] ++ [32] ++
    dig 4 y ++ [32] ++ dig 2 hh ++ [58] ++ dig 2 mm ++ (match ss with | none => [] | some x => 58 :: dig 2 x) ++ [32] ++ z
  ∃ s', parsedateTzP dtQ0 (.str text) s = (.ok (.list (.chain [.int y, .int (m + 1), .int d, .int hh, .int mm, .int (ss.getD 0), .int 0, .int 1, .int (-1),
    match o with | none => .none | some i => .int i])), s')

/-! ### Words, digits and numbers -/

def Digits (l : PStr) : Prop := ∀ c ∈ l, 48 ≤ c ∧ c ≤ 57
theorem dig_digits : ∀ w n, Digits (dig w n)
  | 0, _ => fun _ h => nomatch h
  | w + 1, n => fun c h => (List.mem_append.1 h).elim (dig_digits w _ c) fun h => by rw [List.mem_singleton.1 h]; omega
theorem dig_len : ∀ w n, (dig w n).length = w
  | 0, _ => rfl
  | w + 1, n => by rw [dig, List.length_append, dig_len w]; rfl
theorem Digits.append {a b : PStr} (h : Digits a) (h' : Digits b) : Digits (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

abbrev Solid (w : PStr) : Prop := ∀ c ∈ w, UnicodeObj.isSpace c = false
theorem Digits.solid {l : PStr} (h : Digits l) : Solid l := by
  intro c hc
  have := h c hc
  have all : ∀ c < 58, 48 ≤ c → UnicodeObj.isSpace c = false := by decide
  exact all c (by omega) this.1
theorem Solid.append {a b : PStr} (h : Solid a) (h' : Solid b) : Solid (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)
theorem solid_cons {c : Nat} {l : PStr} (h : UnicodeObj.isSpace c = false) (h' : Solid l) : Solid (c :: l) := fun d hd =>
  (List.mem_cons.1 hd).elim (fun e => e ▸ h) (h' d)

theorem words_app : ∀ (w t : PStr), w ≠ [] → Solid w → wordsT (w ++ 32 :: t) = w :: wordsT t
  | [], _, h, _ => absurd rfl h
  | [c], t, _, hs => by
    have h := hs c (by simp)
    have sp : UnicodeObj.isSpace 32 = true := by decide
    show wordsT (c :: 32 :: t) = _
    rw [words_eq, words_eq 32 t]
    simp only [h, Bool.false_eq_true, ite_false, sp, ite_true]
  | c :: d :: w, t, _, hs => by
    have h := hs c (by simp)
    have h2 := hs d (by simp)
    have ih := words_app (d :: w) t (by simp) fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append] at ih
    show wordsT (c :: d :: (w ++ 32 :: t)) = _
    rw [words_eq, ih]
    simp only [h, h2, Bool.false_eq_true, ite_false]
theorem words_one : ∀ (w : PStr), w ≠ [] → Solid w → wordsT w = [w]
  | [], h, _ => absurd rfl h
  | [c], _, hs => by rw [words_eq]; simp only [hs c (by simp), Bool.false_eq_true, ite_false]
  | c :: d :: w, _, hs => by
    have ih := words_one (d :: w) (by simp) fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rw [words_eq, ih]
    simp only [hs c (by simp), hs d (by simp), Bool.false_eq_true, ite_false]

theorem split_none (c : Nat) : ∀ (w : PStr), c ∉ w → splitCh c w = [w]
  | [], _ => rfl
  | x :: w, h => by
    rw [splitCh, if_neg fun e => h (by simp [e]), split_none c w fun e => h (List.mem_cons_of_mem _ e)]
theorem split_app (c : Nat) (t : PStr) : ∀ (w : PStr), c ∉ w → splitCh c (w ++ c :: t) = w :: splitCh c t
  | [], _ => by show splitCh c (c :: t) = _; rw [splitCh, if_pos rfl]
  | x :: w, h => by
    show splitCh c (x :: (w ++ c :: t)) = _
    rw [splitCh, if_neg fun e => h (by simp [e]), split_app c t w fun e => h (List.mem_cons_of_mem _ e)]

/-- The number that digits write. -/
def val (l : PStr) : Nat := l.foldl (fun n c => 10 * n + (c - 48)) 0
theorem val_dig : ∀ w n, n < 10 ^ w → val (dig w n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | w + 1, n, h => by
    have ih := val_dig w (n / 10) (by rw [Nat.pow_succ] at h; omega)
    unfold val at ih ⊢
    rw [dig, List.foldl_append, ih]
    show 10 * (n / 10) + (48 + n % 10 - 48) = n
    omega

def numT (neg : Bool) (d : PStr) : Option Int :=
  let parts := splitCh 95 d
  if parts.all (fun p => p ≠ [] && p.all JsonMod.isDigit) && (parts.flatten.length ≤ 4300) then
    let n : Int := (parts.flatten.foldl (fun n c => 10 * n + (c - 48)) 0 : Nat)
    some (if neg then -n else n)
  else none
theorem num_digits (neg : Bool) {l : PStr} (h : Digits l) (hn : l ≠ []) (hl : l.length ≤ 4300) : numT neg l = some (if neg then -(val l : Int) else val l) := by
  have s : splitCh 95 l = [l] := split_none 95 l fun e => by have := h 95 e; omega
  have d : l.all JsonMod.isDigit = true := by
    rw [List.all_eq_true]; intro c hc; have := h c hc
    simp only [JsonMod.isDigit]; simp; omega
  unfold numT
  simp only [s, List.all_cons, List.all_nil, d, hn, ne_eq, not_false_eq_true, decide_true, Bool.and_self, List.flatten_cons, List.flatten_nil, List.append_nil, hl, ite_true]
  rfl
theorem map_ascii {l : PStr} (h : ∀ c ∈ l, c < 128) : (l.map fun c => if c < 128 then c else if PyLean.UnicodeObj.isDecimalDigit c then 48 + (PyLean.UnicodeObj.toDecimalDigit c).toNat else 63) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, if_pos (h c (by simp)), ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
theorem Digits.ascii {l : PStr} (h : Digits l) : ∀ c ∈ l, c < 128 := fun c hc => by have := h c hc; omega
theorem int_digits {l : PStr} (h : Digits l) (hn : l ≠ []) (hl : l.length ≤ 4300) : intT l = some (val l : Int) := by
  have e : intT l = numT false l := by
    unfold intT
    rw [map_ascii h.ascii]
    match l, hn with
    | c :: r, _ =>
      have := h c (by simp)
      simp only
      split
      · next e => injection e with e1; omega
      · next e => injection e with e1; omega
      · rfl
  rw [e, num_digits false h hn hl]; rfl
theorem int_plus {l : PStr} (h : Digits l) (hn : l ≠ []) (hl : l.length ≤ 4300) : intT (43 :: l) = some (val l : Int) := by
  have e : intT (43 :: l) = numT false l := by
    unfold intT
    rw [map_ascii fun c hc => (List.mem_cons.1 hc).elim (fun e => by omega) (h.ascii c)]; rfl
  rw [e, num_digits false h hn hl]; rfl
theorem int_minus {l : PStr} (h : Digits l) (hn : l ≠ []) (hl : l.length ≤ 4300) : intT (45 :: l) = some (-(val l : Int)) := by
  have e : intT (45 :: l) = numT true l := by
    unfold intT
    rw [map_ascii fun c hc => (List.mem_cons.1 hc).elim (fun e => by omega) (h.ascii c)]; rfl
  rw [e, num_digits true h hn hl]; rfl
theorem int_dig (w n : Nat) (hw : 0 < w) (hl : w ≤ 4300) (h : n < 10 ^ w) : intT (dig w n) = some (n : Int) := by
  rw [int_digits (dig_digits w n) (fun e => by have := dig_len w n; rw [e] at this; simp at this; omega) (by rw [dig_len]; exact hl), val_dig w n h]

theorem find_none (c : Nat) : ∀ (t : PStr), c ∉ t → findI c t = -1 := by
  intro t h
  have : findT [c] t = none := by
    have := find1P c t
    rw [show t.contains c = false by simpa using h] at this
    simpa using this
  unfold findI; rw [this]
theorem last_ne {l : PStr} (h : 44 ∉ l) : l.getLast? ≠ some 44 := fun e => h (List.mem_of_getLast? e)
theorem comma_none {l : PStr} (h : 44 ∉ l) : commaT l = l := by unfold commaT; rw [if_neg (last_ne h)]
theorem Digits.not {l : PStr} (h : Digits l) {c : Nat} (hc : c < 48 ∨ 57 < c) : c ∉ l := fun e => by have := h c e; omega

/-! ### The zone -/

theorem upper_same : ∀ (t b : PStr) (o : UnicodeObj.CaseOut), (∀ c ∈ t, UnicodeObj.toUpperFull c = [c]) →
    (UnicodeObj.mapLoop (fun b c a => if false = true then UnicodeObj.lowerUcs4 b c a else UnicodeObj.toUpperFull c) b t o).res = o.res ++ t
  | [], _, o, _ => by simp [UnicodeObj.mapLoop]
  | c :: t, b, o, h => by
    rw [UnicodeObj.mapLoop, upper_same t _ _ fun d hd => h d (List.mem_cons_of_mem _ hd)]
    simp only [Bool.false_eq_true, ite_false, UnicodeObj.emit, h c (by simp)]
    simp
theorem upper_digits {l : PStr} (h : Digits l) (x : Nat) (hx : x = 43 ∨ x = 45) : upperT (x :: l) = x :: l := by
  have all : ∀ c < 58, 43 ≤ c → UnicodeObj.toUpperFull c = [c] := by decide +kernel
  exact upper_same (x :: l) [] _ fun c hc => (List.mem_cons.1 hc).elim (fun e => all c (by omega) (by omega)) fun hc => by have := h c hc; exact all c (by omega) (by omega)

theorem zone_digits {l : PStr} (h : Digits l) (x : Nat) (hx : x = 43 ∨ x = 45) :
    zoneT (x :: l) = match intT (x :: l) with | some i => if i = 0 ∧ [45].isPrefixOf (x :: l) = true then none else some i | none => none := by
  unfold zoneT
  have f : (zones.find? fun p => decide (p.1 = x :: l)) = none := by
    rw [List.find?_eq_none]
    intro p hp e
    have all : ∀ p ∈ zones, p.1.head? ≠ some 43 ∧ p.1.head? ≠ some 45 := by decide
    have := all p hp
    rw [of_decide_eq_true e] at this
    simp at this; omega
  simp only [upper_digits h x hx, f]
  rfl

theorem secs (h m : Nat) (hm : m < 60) : secondsT ((100 * h + m : Nat) : Int) = 3600 * h + 60 * m := by
  unfold secondsT
  rw [if_neg (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fmod_eq_emod_of_nonneg _ (by decide)]
  omega
theorem secs_neg (h m : Nat) (hm : m < 60) (h0 : 0 < h + m) : secondsT (-((100 * h + m : Nat) : Int)) = -(3600 * h + 60 * m) := by
  unfold secondsT
  rw [if_pos (by omega), Int.neg_neg, Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fmod_eq_emod_of_nonneg _ (by decide)]
  omega
theorem val_two (h m : Nat) (hh : h < 100) (hm : m < 60) : val (dig 2 h ++ dig 2 m) = 100 * h + m := by
  have e : val (dig 2 h ++ dig 2 m) = 10 * (10 * val (dig 2 h) + (48 + m / 10 % 10 - 48)) + (48 + m % 10 - 48) := by
    unfold val; rw [List.foldl_append]; rfl
  rw [e, val_dig 2 h (by omega)]; omega

theorem zone_ok {z : PStr} {o : Option Int} (h : Zone z o) : (zoneT z).map secondsT = o ∧ z ≠ [] ∧ Solid z := by
  have two (h m : Nat) := (dig_digits 2 h).append (dig_digits 2 m)
  have sp : ∀ x, x = 43 ∨ x = 45 → UnicodeObj.isSpace x = false := by intro x hx; rcases hx with rfl | rfl <;> decide
  have ne (h m : Nat) : dig 2 h ++ dig 2 m ≠ [] := fun e => by have := congrArg List.length e; simp [dig_len] at this
  have ln (h m : Nat) : (dig 2 h ++ dig 2 m).length ≤ 4300 := by simp [dig_len]
  cases h with
  | plus h m hh hm =>
    refine ⟨?_, by simp, solid_cons (sp _ (.inl rfl)) (two h m).solid⟩
    rw [zone_digits (two h m) 43 (.inl rfl), int_plus (two h m) (ne h m) (ln h m), val_two h m hh hm]
    have : [45].isPrefixOf (43 :: (dig 2 h ++ dig 2 m)) = false := by simp [List.isPrefixOf]
    simp only [this, Bool.false_eq_true, and_false, ite_false, Option.map_some, secs h m hm]
  | minus h m hh hm h0 =>
    refine ⟨?_, by simp, solid_cons (sp _ (.inr rfl)) (two h m).solid⟩
    rw [zone_digits (two h m) 45 (.inr rfl), int_minus (two h m) (ne h m) (ln h m), val_two h m hh hm]
    have : ¬ (-((100 * h + m : Nat) : Int)) = 0 := by omega
    simp only [this, false_and, ite_false, Option.map_some, secs_neg h m hm h0]
  | unknown => exact ⟨by decide +kernel, by decide, by decide⟩
  | name n h hm =>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide +kernel, by decide, by decide⟩

/-! ### The whole date -/

theorem month_ok (m : Fin 12) (dd : PStr) : monthT dd (monthAbbr.getD m []) = some (dd, Email.lower (monthAbbr.getD m [])) ∧
    monthN (Email.lower (monthAbbr.getD m [])) = m + 1 ∧ monthAbbr.getD m [] ≠ [] ∧ Solid (monthAbbr.getD m []) := by
  have a : ∀ m : Fin 12, Email.lower (monthAbbr.getD m []) ∈ monthNames ∧
    monthN (Email.lower (monthAbbr.getD m [])) = m + 1 ∧ monthAbbr.getD m [] ≠ [] ∧ ∀ c ∈ monthAbbr.getD m [], UnicodeObj.isSpace c = false := by decide +kernel
  exact ⟨by unfold monthT; rw [if_pos (a m).1], (a m).2⟩

/-- The time of day. -/
def clock (hh mm : Nat) (ss : Option Nat) : PStr := dig 2 hh ++ 58 :: (dig 2 mm ++ match ss with | none => [] | some x => 58 :: dig 2 x)
theorem clock_ok (hh mm : Nat) (ss : Option Nat) : timeT (clock hh mm ss) = some (dig 2 hh, dig 2 mm, .str (match ss with | none => cs "0" | some x => dig 2 x)) ∧
    clock hh mm ss ≠ [] ∧ Solid (clock hh mm ss) ∧ commaT (clock hh mm ss) = clock hh mm ss := by
  have n (k : Nat) : 58 ∉ dig 2 k := (dig_digits 2 k).not (by omega)
  have col : UnicodeObj.isSpace 58 = false := by decide
  have tail : Solid (dig 2 mm ++ match ss with | none => [] | some x => 58 :: dig 2 x) :=
    (dig_digits 2 mm).solid.append (by cases ss with
      | none => exact fun _ h => nomatch h
      | some x => exact solid_cons col (dig_digits 2 x).solid)
  refine ⟨?_, by simp [clock], (dig_digits 2 hh).solid.append (solid_cons col tail), comma_none ?_⟩
  · unfold timeT clock
    rw [split_app 58 _ _ (n hh)]
    cases ss with
    | none => simp only [List.append_nil]; rw [split_none 58 _ (n mm)]; rfl
    | some x => simp only; rw [split_app 58 _ _ (n mm), split_none 58 _ (n x)]; rfl
  · have k (x : Nat) : 44 ∉ dig 2 x := (dig_digits 2 x).not (by omega)
    unfold clock
    cases ss <;> simp [k]

theorem body_ok (dd : PStr) (d : Nat) (hd : Digits dd) (hd0 : dd ≠ []) (hd1 : intT dd = some (d : Int)) (m : Fin 12) (y hh mm : Nat) (ss : Option Nat) (z : PStr)
    (h1 : 100 ≤ y) (h2 : y < 10000) (h3 : hh < 100) (h4 : mm < 100) (h5 : ∀ x, ss = some x → x < 100) :
    bodyT dd (monthAbbr.getD m []) (dig 4 y) (clock hh mm ss) z = some ((y : Int), (m : Int) + 1, (d : Int), (hh : Int), (mm : Int), ((ss.getD 0 : Nat) : Int), (zoneT z).map secondsT) := by
  obtain ⟨m1, m2, m3, _⟩ := month_ok m dd
  obtain ⟨c1, _, _, c4⟩ := clock_ok hh mm ss
  have yd := dig_digits 4 y
  have yn : dig 4 y ≠ [] := fun e => by have := dig_len 4 y; rw [e] at this; simp at this
  have hy : yearT (dig 4 y) (clock hh mm ss) z = some (dig 4 y, clock hh mm ss, z) := by
    unfold yearT
    rw [find_none 58 _ (yd.not (by omega))]
    simp only [show ¬ (-1 : Int) > 0 by decide, ite_false, comma_none (yd.not (c := 44) (by omega)), yn, c4]
    have all : ∀ k < 10, Email.isdigitStr [48 + k] = true := by decide +kernel
    have : (dig 4 y).headD 0 = 48 + y / 10 / 10 / 10 % 10 := rfl
    rw [this, if_pos (all _ (by omega))]
  unfold bodyT
  rw [if_neg (fun e => e.elim hd0 fun e => e.elim m3 yn)]
  simp only [Option.bind_eq_bind, m1, Option.bind_some, hy, c1, m2, comma_none (hd.not (c := 44) (by omega)), hd1, int_dig 4 y (by decide) (by decide) (by omega),
    int_dig 2 hh (by decide) (by decide) (by omega), int_dig 2 mm (by decide) (by decide) (by omega)]
  have cy : centuryT y = y := by unfold centuryT; rw [if_neg (by omega)]
  cases ss with
  | none => simp only [intV, show intT (cs "0") = some 0 by decide +kernel, Option.bind_some, cy]; rfl
  | some x => simp only [intV, int_dig 2 x (by decide) (by decide) (by have := h5 x rfl; omega), Option.bind_some, cy, Option.getD_some]

theorem dateLaw_proven : DateLaw := by
  intro w d short m y hh mm ss z o s hd hs h1 h2 h3 h4 h5 hz
  intro text
  obtain ⟨z1, z2, z3⟩ := zone_ok hz
  -- the day of the month
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = if short = true then dig 1 d else dig 2 d := ⟨_, rfl⟩
  have a1 : Digits dd := by rw [hdd]; split <;> exact dig_digits _ _
  have a2 : dd ≠ [] := by rw [hdd]; intro e; have := congrArg List.length e; split at this <;> simp [dig_len] at this
  have a3 : intT dd = some (d : Int) := by
    rw [hdd]; split
    · rename_i h; exact int_dig 1 d (by decide) (by decide) (by have := hs h; omega)
    · exact int_dig 2 d (by decide) (by decide) (by omega)
  have a4 : ¬ ([44].isSuffixOf dd = true ∨ Email.lower dd ∈ dayNames) ∧ ¬ 0 ≤ Path.rfind 44 dd := by
    have all : ∀ d < 100, ∀ dd ∈ [dig 1 d, dig 2 d], ¬ ([44].isSuffixOf dd = true ∨ Email.lower dd ∈ dayNames) ∧ ¬ 0 ≤ Path.rfind 44 dd := by decide +kernel
    exact all d hd dd (by rw [hdd]; split <;> simp)
  have b3 := (month_ok m dd).2.2
  have c := clock_ok hh mm ss
  have yn : dig 4 y ≠ [] := fun e => by have := dig_len 4 y; rw [e] at this; simp at this
  let five := [dd, monthAbbr.getD m [], dig 4 y, clock hh mm ss, z]
  have tail : ∀ t, t = dd ++ 32 :: (monthAbbr.getD m [] ++ 32 :: (dig 4 y ++ 32 :: (clock hh mm ss ++ 32 :: z))) → wordsT t = five := by
    intro t e
    rw [e, words_app _ _ a2 a1.solid, words_app _ _ b3.1 b3.2, words_app _ _ yn (dig_digits 4 y).solid, words_app _ _ c.2.1 c.2.2.1, words_one z z2 z3]
  have day : dayT (wordsT text) = five ∧ wordsT text ≠ [] := by
    cases w with
    | none =>
      rw [tail text (by simp only [text, clock, hdd, List.nil_append, List.append_assoc, List.cons_append])]
      exact ⟨by rw [show five = dd :: _ from rfl, dayT_cons, if_neg a4.1, if_neg a4.2], by simp [five]⟩
    | some i =>
      have e : text = (dayAbbr.getD i [] ++ [44]) ++ 32 :: (dd ++ 32 :: (monthAbbr.getD m [] ++ 32 :: (dig 4 y ++ 32 :: (clock hh mm ss ++ 32 :: z)))) := by
        have : cs ", " = [44, 32] := by decide
        simp only [text, this, clock, hdd, List.nil_append, List.append_assoc, List.cons_append]
      have all : ∀ i : Fin 7, dayAbbr.getD i [] ++ [44] ≠ [] ∧ (∀ c ∈ dayAbbr.getD i [] ++ [44], UnicodeObj.isSpace c = false) ∧ [44].isSuffixOf (dayAbbr.getD i [] ++ [44]) = true := by decide +kernel
      rw [e, words_app _ _ (all i).1 (all i).2.1, tail _ rfl]
      exact ⟨by rw [dayT_cons, if_pos (.inl (all i).2.2)], by simp⟩
  have run : dateT text = some ((y : Int), (m : Int) + 1, (d : Int), (hh : Int), (mm : Int), ((ss.getD 0 : Nat) : Int), o) := by
    unfold dateT
    rw [if_neg day.2, day.1]
    have : cutZone (dashT five) = five := by simp [five, dashT, cutZone]
    simp only [this]
    rw [if_neg (by simp [five])]
    rw [← z1]
    exact body_ok dd d a1 a2 a3 m y hh mm ss z h1 h2 h3 h4 h5
  obtain ⟨v, s1, e, hv⟩ := r_date text s
  subst hv
  rw [run] at e
  exact ⟨s1, by cases o <;> exact e⟩

/-! ### `quote` -/

/-- A reader of what stands between the quotes of a quoted string, RFC 5322, section 3.2.4: a backslash stands for the character after it; `none` at a bare
quote and at a backslash that is the last character. -/
def readQ : PStr → Option PStr
  | [] => some []
  | 92 :: c :: t => (readQ t).map (c :: ·)
  | 92 :: [] => none
  | c :: t => if c = 34 then none else (readQ t).map (c :: ·)

/-- For every text `t`, `quote(t)` is a text that can stand between quotes, and is read as `t`. -/
def QuoteLaw : Prop := ∀ (t : PStr) (s : St), ∃ q, quoteStrP emR0 (.str t) s = (.ok (.str q), s) ∧ readQ q = some t

theorem repl1 (c : Nat) (new : PStr) : ∀ (n : Nat) (t : PStr), t.length ≤ n → replT [c] new n t = t.flatMap fun x => if x = c then new else [x]
  | 0, t, h => by rw [List.length_eq_zero_iff.1 (by omega : t.length = 0)]; rfl
  | n + 1, [], _ => rfl
  | n + 1, x :: t, h => by
    have ih := repl1 c new n t (by simpa using h)
    rw [replT, List.flatMap_cons, ← ih]
    by_cases e : x = c
    · subst e; simp [List.isPrefixOf]
    · have : ¬ c = x := fun h => e h.symm
      simp [List.isPrefixOf, e, this]

theorem quoteLaw_proven : QuoteLaw := by
  intro t s
  refine ⟨_, rfl, ?_⟩
  have e1 : cs "\\" = [92] := by decide
  have e2 : cs "\\\\" = [92, 92] := by decide
  have e3 : cs "\"" = [34] := by decide
  have e4 : cs "\\\"" = [92, 34] := by decide
  simp only [e1, e2, e3, e4]
  rw [repl1 92 _ _ t (Nat.le_refl _), repl1 34 _ _ _ (Nat.le_refl _)]
  induction t with
  | nil => rfl
  | cons c t ih =>
    rw [List.flatMap_cons, List.flatMap_append]
    by_cases a : c = 92
    · subst a
      refine Eq.trans (b := (readQ _).map (92 :: ·)) rfl ?_
      exact (congrArg _ ih).trans rfl
    · by_cases b : c = 34
      · subst b
        refine Eq.trans (b := (readQ _).map (34 :: ·)) rfl ?_
        exact (congrArg _ ih).trans rfl
      · simp only [a, ite_false, List.flatMap_cons, List.flatMap_nil, b, List.append_nil, List.cons_append, List.nil_append]
        rw [readQ.eq_def]
        split
        · rename_i h; simp at h
        · rename_i h; simp at h; exact absurd h.1 a
        · rename_i h; simp at h; exact absurd h.1 a
        · rename_i h; cases h; rw [if_neg b, ih]; rfl

end PyLean.TextLibs.Em
