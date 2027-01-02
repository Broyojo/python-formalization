import PyLean.CoreLibs.Tmk.Laws

/-! The conversions of times, strftime(), the time zone functions and the module itself follow their laws. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Tmk
open PyLean.Binary64 (F64)
variable {S : Type}

theorem obj_eq (W : World S) (c : Call) (s : S) : W.obj c s = gives W c s := rfl
theorem act_eq (W : World S) (c : Call) (s : S) : W.act c s = does W [c] s := rfl

/-! ## struct_time -/
theorem put_bad (W : World S) (v : Obj) (l : List (Call × Nat)) (s : S) : l.foldl (fun r c => putItem W v r c.2 c.1) (false, s) = (false, s) := by
  induction l with | nil => rfl | cons a l h =>
    have e : putItem W v (false, s) a.2 a.1 = (false, s) := by unfold putItem; simp
    rw [List.foldl_cons, e]; exact h
theorem set_eq (W : World S) (v : Obj) (l : List (Call × Nat)) (s : S) : setItems W v (l.map fun c => (c.2, c.1)) s =
    (let r := l.foldl (fun r c => putItem W v r c.2 c.1) (true, s); (if r.1 then v else 0, r.2)) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l h =>
    rw [List.map_cons, List.foldl_cons]
    unfold setItems
    by_cases g : (gives W a.1 s).1 = 0
    · have e : putItem W v (true, s) a.2 a.1 = (false, does W [.decref v] (gives W a.1 s).2) := by unfold putItem; simp [g]
      simp only [e, put_bad, obj_eq, g, if_true]; rfl
    · have e : putItem W v (true, s) a.2 a.1 = (true, does W [.setItem v a.2 (gives W a.1 s).1] (gives W a.1 s).2) := by unfold putItem; simp [g]
      simp only [e, obj_eq, g, if_false]; exact h _
theorem tuple_eq (W : World S) (p : Tm) (s : S) : tmtotuple W p s = TupleOf W p s := by
  unfold tmtotuple TupleOf
  simp only [obj_eq]
  by_cases h : (gives W .newStruct s).1 = 0
  · simp only [h, if_true]
  · simp only [h, if_false]
    exact set_eq W _ (([.long (int32 (p.year + 1900)), .long (int32 (p.mon + 1)), .long p.mday, .long p.hour, .long p.min, .long p.sec,
      .long ((int32 (p.wday + 6)).tmod 7), .long (int32 (p.yday + 1)), .long p.isdst, .decodeLocale p.zone, .long p.gmtoff] : List Call).zipIdx) _
theorem seconds_eq (W : World S) (f : String) (s : S) : parseTimeT W f s = Seconds W f s := by
  unfold parseTimeT Seconds NONE
  dsimp only
  split
  · rfl
  · generalize ((W.ask (.parse f) s).1.xs.getD 0 0).toNat = o
    by_cases h : o ≤ 1
    · rw [if_pos (show o = 0 ∨ o = 1 by omega), if_pos h]
    · rw [if_neg (show ¬ (o = 0 ∨ o = 1) by omega), if_neg h]
      by_cases g : (W.ask (.toTimeT o 0) (W.ask (.parse f) s).2).1.r = -1 <;> simp only [g, if_true, if_false]
theorem gmtime_eq (W : World S) (m : Obj) (s : S) : gmtime W m s = Tuple W m (Broken W .gmtime (Seconds W "|O:gmtime" s)) := by
  unfold gmtime Tuple Broken
  rw [seconds_eq]
  rcases Seconds W "|O:gmtime" s with ⟨_ | t, s⟩
  · rfl
  · by_cases h : (W.ask (.gmtime t) s).1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_true, if_false, tuple_eq]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]
theorem localtime_eq (W : World S) (m : Obj) (s : S) : localtime W m s = Tuple W m (Broken W .localtime (Seconds W "|O:localtime" s)) := by
  unfold localtime Tuple Broken
  rw [seconds_eq]
  rcases Seconds W "|O:localtime" s with ⟨_ | t, s⟩
  · rfl
  · by_cases h : (W.ask (.localtime t) s).1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_true, if_false, tuple_eq]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]
theorem zone_eq (W : World S) (o : Obj) (x : List Int) (s : S) : structZone W o (tmOf fun i => x.getD i 0) s = Zoned W o (fields x) s := by
  rw [show tmOf (fun i => x.getD i 0) = fields x from rfl]
  have z : (fields x).zone = none := rfl
  generalize fields x = p at *
  obtain ⟨y, mo, md, ho, mi, se, wd, yd, is, zo, gm⟩ := p
  dsimp only at z; subst z
  obtain ⟨ask, chars⟩ := W
  unfold structZone Zoned
  dsimp only [obj_eq, NONE]
  generalize ask (.isStruct o) s = k
  by_cases h : k.1.r = 0
  · simp only [h, ne_eq, not_true_eq_false, if_true, if_false]
  · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]
    generalize gives (World.mk ask chars) (.getItem o 9) k.2 = i
    by_cases a : i.1 = 1
    · simp only [a, not_true_eq_false, if_true, if_false, Bool.false_eq_true, false_and]
      generalize gives (World.mk ask chars) (.getItem o 10) _ = j
      by_cases b : j.1 = 1
      · simp only [b, not_true_eq_false, if_true, if_false]
      · simp only [b, not_false_eq_true, if_true, if_false]
        generalize ask .occurred _ = e
        by_cases c : e.1.r = 0
        · simp only [c, not_true_eq_false, if_true, if_false]
        · simp only [c, not_false_eq_true, if_true, if_false]
    · simp only [a, not_false_eq_true, if_true, if_false, true_and]
      generalize ask (.asUtf8 i.1) i.2 = z
      cases h : z.1.text with
      | none => simp
      | some t =>
        simp only [Option.isNone_some, Bool.false_eq_true, if_false, reduceCtorEq]
        generalize gives (World.mk ask chars) (.getItem o 10) _ = j
        by_cases b : j.1 = 1
        · simp only [b, not_true_eq_false, if_true, if_false]
        · simp only [b, not_false_eq_true, if_true, if_false]
          generalize ask .occurred _ = e
          by_cases c : e.1.r = 0
          · simp only [c, not_true_eq_false, if_true, if_false]
          · simp only [c, not_false_eq_true, if_true, if_false]
theorem fromTuple_eq (W : World S) (o : Obj) (f : String) (s : S) : gettmarg W o f s = FromTuple W o f s := by
  unfold gettmarg FromTuple
  simp only [zone_eq]
  rfl
theorem check_eq (W : World S) (b : Tm) (s : S) : checktm W b s = Checked W b s := by
  have hm : (b.mon ≠ -1 ∧ (b.mon < 0 ∨ b.mon > 11)) ↔ ¬ (-1 ≤ b.mon ∧ b.mon ≤ 11) := by omega
  have hd : (b.mday ≠ 0 ∧ (b.mday < 0 ∨ b.mday > 31)) ↔ ¬ (0 ≤ b.mday ∧ b.mday ≤ 31) := by omega
  have hh : (b.hour < 0 ∨ b.hour > 23) ↔ ¬ (0 ≤ b.hour ∧ b.hour ≤ 23) := by omega
  have hn : (b.min < 0 ∨ b.min > 59) ↔ ¬ (0 ≤ b.min ∧ b.min ≤ 59) := by omega
  have hs : (b.sec < 0 ∨ b.sec > 61) ↔ ¬ (0 ≤ b.sec ∧ b.sec ≤ 61) := by omega
  have hw : (b.wday < 0) ↔ ¬ (0 ≤ b.wday) := by omega
  have hy : (b.yday ≠ -1 ∧ (b.yday < 0 ∨ b.yday > 365)) ↔ ¬ (-1 ≤ b.yday ∧ b.yday ≤ 365) := by omega
  unfold checktm
  simp only [apply_ite Tm.mday, apply_ite Tm.hour, apply_ite Tm.min, apply_ite Tm.sec, apply_ite Tm.wday, apply_ite Tm.yday, ite_self]
  simp only [hm, hd, hh, hn, hs, hw, hy]
  unfold Checked wrongField
  by_cases a1 : -1 ≤ b.mon ∧ b.mon ≤ 11
  · by_cases a2 : 0 ≤ b.mday ∧ b.mday ≤ 31
    · by_cases a3 : 0 ≤ b.hour ∧ b.hour ≤ 23
      · by_cases a4 : 0 ≤ b.min ∧ b.min ≤ 59
        · by_cases a5 : 0 ≤ b.sec ∧ b.sec ≤ 61
          · by_cases a6 : 0 ≤ b.wday
            · by_cases a7 : -1 ≤ b.yday ∧ b.yday ≤ 365
              · have e1 : max b.mon 0 = if b.mon = -1 then 0 else b.mon := by split <;> omega
                have e2 : max b.mday 1 = if b.mday = 0 then 1 else b.mday := by split <;> omega
                have e3 : max b.yday 0 = if b.yday = -1 then 0 else b.yday := by split <;> omega
                rw [e1, e2, e3]
                by_cases m : b.mon = -1 <;> by_cases d : b.mday = 0 <;> by_cases y : b.yday = -1 <;> simp [a1, a2, a3, a4, a5, a6, a7, m, d, y]
              · simp [a1, a2, a3, a4, a5, a6, a7]; rfl
            · simp [a1, a2, a3, a4, a5, a6]; rfl
          · simp [a1, a2, a3, a4, a5]; rfl
        · simp [a1, a2, a3, a4]; rfl
      · simp [a1, a2, a3]; rfl
    · simp [a1, a2]; rfl
  · simp [a1]; rfl

/-! ## strftime() -/
theorem grow_eq (W : World S) (f : List Nat) (t : Tm) (n : Nat) (b size : Nat) (s : S) (h : 2305843009213693952 ≤ size * 2 ^ n) :
    Grown W f t b size s (strftime1 W f t (n + 1) b size s) := by
  obtain ⟨ask, chars⟩ := W
  induction n generalizing b size s with
  | zero =>
    unfold strftime1
    rw [if_pos (by unfold MAXSIZE; omega)]
    exact .huge (by omega)
  | succ n ih =>
    unfold strftime1
    dsimp only [obj_eq]
    by_cases a : size > MAXSIZE
    · rw [if_pos a]; exact .huge (by unfold MAXSIZE at a; omega)
    · have a' : size ≤ 2305843009213693951 := by unfold MAXSIZE at a; omega
      rw [if_neg a, show size * 4 = 4 * size by omega]
      by_cases r : (gives (World.mk ask chars) (.realloc b (4 * size)) s).1 = 0
      · rw [if_pos r]; exact .none a' r
      · rw [if_neg r]
        by_cases e : ((ask (.wcsftime size f t) (gives (World.mk ask chars) (.realloc b (4 * size)) s).2).1.text.getD []).length = 0 ∧ size < 256 * f.length
        · rw [if_pos e]
          refine .again a' r (List.length_eq_zero_iff.1 e.1) e.2 ?_
          rw [show size + size = 2 * size by omega]
          exact ih _ _ _ (by rw [Nat.pow_succ] at h; rw [Nat.mul_comm 2 size, Nat.mul_assoc, Nat.mul_comm 2]; exact h)
        · rw [if_neg e]
          refine .done a' r rfl ?_
          by_cases z : (ask (.wcsftime size f t) (gives (World.mk ask chars) (.realloc b (4 * size)) s).2).1.text.getD [] = []
          · right
            have : ¬ size < 256 * f.length := fun q => e ⟨by rw [z]; rfl, q⟩
            omega
          · exact .inl z
theorem ascii_eq (l : List Nat) : readAscii l = (l.takeWhile (fun c => 0 < c ∧ c < 128), l.dropWhile (fun c => 0 < c ∧ c < 128)) := by
  induction l with
  | nil => rfl
  | cons c l h =>
    unfold readAscii
    by_cases g : c = 0 ∨ c > 127
    · rw [if_pos g, List.takeWhile_cons, List.dropWhile_cons]; simp [show ¬ (0 < c ∧ c < 128) by omega]
    · rw [if_neg g, List.takeWhile_cons, List.dropWhile_cons, h]; simp [show (0 < c ∧ c < 128) by omega]
theorem plain_eq (l : List Nat) : readPlain l = (l.takeWhile (· ≠ 37), l.dropWhile (· ≠ 37)) := by
  induction l with
  | nil => rfl
  | cons c l h =>
    unfold readPlain
    by_cases g : c = 37
    · rw [if_pos g, List.takeWhile_cons, List.dropWhile_cons]; simp [g]
    · rw [if_neg g, List.takeWhile_cons, List.dropWhile_cons, h]; simp [g]
theorem write_bad (W : World S) (one) (w f : Obj) (l : List (List Nat × List Nat)) (r : Writing) (s : S) (h : r.ok = false) :
    l.foldl (Write W one w f) (r, s) = (r, s) := by
  induction l with | nil => rfl | cons a l i =>
    have e : Write W one w f (r, s) a = (r, s) := by unfold Write; simp only [h, if_true]
    rw [List.foldl_cons, e]; exact i
theorem loop_eq (W : World S) (w f : Obj) (t : Tm) (n : Nat) (i : Nat) (l : List Nat) (b size : Nat) (s : S) :
    formatLoop W w f t n i l b size s =
      (let r := (Parts n l).foldl (Write W (fun a => strftime1 W a t 64) w f) (⟨true, b, size, i⟩, s); ((r.1.ok, r.1.buf), r.2)) := by
  induction n generalizing i l b size s with
  | zero => rfl
  | succ n ih =>
    unfold formatLoop Parts
    cases l with
    | nil => rfl
    | cons c l =>
      rw [if_neg (show ¬ (c :: l).isEmpty = true by simp), if_neg (show ¬ c :: l = [] by simp), List.foldl_cons, ascii_eq]
      dsimp only
      generalize (c :: l).takeWhile (fun c => decide (0 < c ∧ c < 128)) = a
      generalize (c :: l).dropWhile (fun c => decide (0 < c ∧ c < 128)) = m
      rw [plain_eq]
      dsimp only
      generalize m.takeWhile (· ≠ 37) = p
      generalize m.dropWhile (· ≠ 37) = q
      have copy : ∀ (b size : Nat) (s : S), (if (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).1.r < 0 then ((false, b), (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).2)
            else formatLoop W w f t n (i + a.length + p.length) q b size (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).2) =
          (let r := (Parts n q).foldl (Write W (fun a => strftime1 W a t 64) w f)
            (⟨decide (0 ≤ (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).1.r), b, size, i + a.length + p.length⟩, (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).2); ((r.1.ok, r.1.buf), r.2)) := by
        intro b size s
        by_cases g : (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).1.r < 0
        · rw [if_pos g]; dsimp only; rw [write_bad _ _ _ _ _ _ _ (by simp; omega)]; simp; omega
        · rw [if_neg g, ih, show decide (0 ≤ (W.ask (.writeSub w f (i + a.length) (i + a.length + p.length)) s).1.r) = true by simp; omega]
      cases a with
      | nil =>
        have e : Write W (fun a => strftime1 W a t 64) w f (⟨true, b, size, i⟩, s) ([], p) = (⟨decide (0 ≤ (W.ask (.writeSub w f (i + 0) (i + 0 + p.length)) s).1.r), b, size, i + 0 + p.length⟩, (W.ask (.writeSub w f (i + 0) (i + 0 + p.length)) s).2) := by
          unfold Write; simp
        rw [e]
        exact copy b size s
      | cons x a =>
        have e : Write W (fun a => strftime1 W a t 64) w f (⟨true, b, size, i⟩, s) (x :: a, p) =
            (let u := strftime1 W (x :: a) t 64 b size s
             let r := W.ask (.writeStr w u.1.1) u.2
             let c := W.ask (.writeSub w f (i + (a.length + 1)) (i + (a.length + 1) + p.length)) (does W [.decref u.1.1] r.2)
             if u.1.1 = 0 then (⟨false, u.1.2.1, u.1.2.2, i + (a.length + 1)⟩, u.2)
             else if r.1.r < 0 then (⟨false, u.1.2.1, u.1.2.2, i + (a.length + 1)⟩, does W [.decref u.1.1] r.2)
             else (⟨decide (0 ≤ c.1.r), u.1.2.1, u.1.2.2, i + (a.length + 1) + p.length⟩, c.2)) := by
          unfold Write; simp
        rw [e]
        simp only [List.length_cons, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, if_true]
        generalize strftime1 W (x :: a) t 64 b size s = u
        by_cases z : u.1.1 = 0
        · simp only [z, if_true, Bool.not_false]
          rw [write_bad _ _ _ _ _ _ _ rfl]
        · simp only [z, if_false]
          by_cases r : (W.ask (.writeStr w u.1.1) u.2).1.r < 0
          · rw [if_pos r]
            rw [write_bad _ _ _ _ _ _ _ rfl]
            rw [if_pos (by simp; exact r)]; rfl
          · rw [if_neg r]
            rw [if_neg (by simp; exact Int.not_lt.1 r)]
            exact copy _ _ _
theorem isdst_eq (b : Tm) : (if b.isdst < -1 then { b with isdst := -1 } else if b.isdst > 1 then { b with isdst := 1 } else b) = { b with isdst := max (-1) (min b.isdst 1) } := by
  have : max (-1) (min b.isdst 1) = if b.isdst < -1 then -1 else if b.isdst > 1 then 1 else b.isdst := by
    split
    · omega
    · split <;> omega
  rw [this]; split
  · rfl
  · split <;> rfl
theorem given_eq (W : World S) (o : Obj) (f : String) (s : S) : timeOrNow W o f s = Given W o f s := by
  unfold timeOrNow Given Broken
  simp only [fromTuple_eq, check_eq]
  obtain ⟨ask, chars⟩ := W
  by_cases h : o = 0
  · simp only [h, if_true]
    generalize ask .time s = n
    generalize ask (.localtime n.1.r) n.2 = k
    by_cases g : k.1.r = 0
    · simp only [g, ne_eq, not_true_eq_false, if_true, if_false]
    · simp only [g, ne_eq, not_false_eq_true, if_true, if_false]
  · simp only [h, if_false]; rfl
theorem strftime_eq (W : World S) (m : Obj) (s : S) : strftime W m s = StrftimeSays W m s := by
  unfold strftime StrftimeSays
  dsimp only
  split
  · rfl
  · simp only [given_eq, act_eq]
    rcases Given W ((W.ask (.parse "U|O:strftime") s).1.xs.getD 1 0).toNat "iiiiiiiii;strftime(): illegal time tuple argument" (does W [.moduleState m] (W.ask (.parse "U|O:strftime") s).2) with ⟨_ | b, s⟩
    · rfl
    · simp only [isdst_eq, loop_eq, obj_eq]
      unfold Formatted
      dsimp only
      generalize W.chars _ = l
      rw [show MAXSIZE - 1 = 2305843009213693950 from rfl, show (l.length + 1) * 4 = 4 * (l.length + 1) by omega]
      split
      · rfl
      · split
        · rfl
        · split
          · rename_i h; rw [h]; rfl
          · rfl

/-! ## asctime(), ctime(), mktime() -/
theorem names_eq (t : Tm) (h : sane t) :
    ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].getD t.wday.toNat "" = String.ofList (("SunMonTueWedThuFriSat".toList.drop (3 * t.wday.toNat)).take 3) ∧
    ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].getD t.mon.toNat "" = String.ofList (("JanFebMarAprMayJunJulAugSepOctNovDec".toList.drop (3 * t.mon.toNat)).take 3) := by
  have a : ∀ n < 7, ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].getD n "" = String.ofList (("SunMonTueWedThuFriSat".toList.drop (3 * n)).take 3) := by decide +kernel
  have b : ∀ n < 12, ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].getD n "" = String.ofList (("JanFebMarAprMayJunJulAugSepOctNovDec".toList.drop (3 * n)).take 3) := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨a _ (by omega), b _ (by omega)⟩
theorem asctimeOf_eq (W : World S) (t : Tm) (s : S) (h : sane t) : asctimeOf W t s = gives W (.str (dated t)) s := by
  unfold asctimeOf dated
  dsimp only
  rw [(names_eq t h).1, (names_eq t h).2, show int32 (1900 + t.year) = (t.year + 1900 + 2147483648) % 4294967296 - 2147483648 by unfold int32; rw [Int.add_comm 1900]; rfl]
  rfl
theorem checked_sane (W : World S) (b c : Tm) (s r : S) (h : Checked W b s = (some c, r)) (w : b.wday ≤ 6) : sane c := by
  unfold Checked at h
  cases e : wrongField b with
  | some t => rw [e] at h; simp at h
  | none =>
    rw [e] at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]
    unfold wrongField at e
    simp only [Option.map_eq_none_iff, List.find?_eq_none, List.mem_cons, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at e
    have a := e _ (.inl rfl)
    have b6 := e _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    simp only [decide_eq_true_eq, Bool.not_eq_false', Bool.not_eq_true, Bool.not_not, decide_eq_false_iff_not] at a b6
    unfold sane; dsimp only
    omega
theorem fields_wday (x : List Int) : (fields x).wday ≤ 6 := by
  unfold fields; dsimp only
  have := Int.tmod_lt_of_pos ((x.getD 6 0 + 1 + 2147483648) % 4294967296 - 2147483648) (show (0 : Int) < 7 by decide)
  omega
theorem from_wday (W : World S) (o : Obj) (f : String) (s r : S) (b : Tm) (h : FromTuple W o f s = (some b, r)) : b.wday ≤ 6 := by
  have q := fields_wday (W.ask (.parseOf o f) (W.ask (.isTuple o) s).2).1.xs
  unfold FromTuple Zoned at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Prod.mk.injEq, Option.some.injEq] at h; rw [← h.1]; exact q)
theorem given_sane (W : World S) (hW : Sane W) (o : Obj) (f : String) (s r : S) (b : Tm) (h : Given W o f s = (some b, r)) : sane b := by
  unfold Given Broken at h
  split at h
  · dsimp only at h
    split at h
    · rename_i g; simp only [Prod.mk.injEq, Option.some.injEq] at h; rw [← h.1]; exact hW _ _ g
    · simp at h
  · rcases e : FromTuple W o f s with ⟨_ | c, t⟩
    · rw [e] at h; simp at h
    · rw [e] at h; exact checked_sane W c b t r h (from_wday W o f s t c e)
theorem asctime_eq (W : World S) (m : Obj) (s : S) (hW : Sane W) : asctime W m s =
    (let p := W.ask (.unpack "asctime" 0 1) s
     if p.1.r = 0 then (0, p.2) else Dated W (Given W (p.1.xs.getD 0 0).toNat "iiiiiiiii;asctime(): illegal time tuple argument" (does W [.moduleState m] p.2))) := by
  unfold asctime
  dsimp only
  split
  · rfl
  · rw [act_eq]
    generalize does W [.moduleState m] _ = s
    generalize ((W.ask (.unpack "asctime" 0 1) _).1.xs.getD 0 0).toNat = o
    rw [given_eq]
    rcases h : Given W o "iiiiiiiii;asctime(): illegal time tuple argument" s with ⟨_ | b, t⟩
    · rfl
    · exact asctimeOf_eq W b t (given_sane W hW _ _ _ _ _ h)
theorem ctime_eq (W : World S) (s : S) (hW : Sane W) : ctime W s = Dated W (Broken W .localtime (Seconds W "|O:ctime" s)) := by
  unfold ctime Dated Broken
  rw [seconds_eq]
  rcases Seconds W "|O:ctime" s with ⟨_ | t, s⟩
  · rfl
  · by_cases h : (W.ask (.localtime t) s).1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_true, if_false]; exact asctimeOf_eq W _ _ (hW _ _ h)
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]
theorem mktime_eq (W : World S) (m o : Obj) (s : S) : mktime W m o s = MktimeSays W m o s := by
  unfold mktime MktimeSays
  simp only [act_eq, fromTuple_eq]
  rcases FromTuple W o "iiiiiiiii;mktime(): illegal time tuple argument" (does W [.moduleState m] s) with ⟨_ | b, s⟩ <;> rfl

/-! ## The time zone and the module -/
theorem all_bad (W : World S) (l : List Call) (s : S) : all W l (false, s) = (false, s) := by
  unfold all; induction l with | nil => rfl | cons a l h => simpa using h
theorem steps_eq (W : World S) (l : List Call) (s : S) : steps W l s = all W l (true, s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l h =>
    unfold steps
    have e : all W (c :: l) (true, s) = all W l (decide (0 ≤ (W.ask c s).1.r), (W.ask c s).2) := rfl
    rw [e]
    by_cases g : (W.ask c s).1.r < 0
    · simp only [g, if_true]; rw [show decide (0 ≤ (W.ask c s).1.r) = false by simp; omega, all_bad]
    · simp only [g, if_false]; rw [show decide (0 ≤ (W.ask c s).1.r) = true by simp; omega, h]
theorem zones_eq (W : World S) (m : Obj) (jan jul : Tm) (s : S) : addZone W m (-jan.gmtoff) (-jul.gmtoff) (getZone 9 jan) (getZone 9 jul) s = Zones W m jan jul s := by
  have far : (-jan.gmtoff < -172800 ∨ -jan.gmtoff > 172800 ∨ -jul.gmtoff < -172800 ∨ -jul.gmtoff > 172800) ↔
      (decide (172800 < jan.gmtoff ∨ jan.gmtoff < -172800) = true ∨ decide (172800 < jul.gmtoff ∨ jul.gmtoff < -172800) = true) := by
    simp only [decide_eq_true_eq]; omega
  unfold addZone Zones getZone
  simp only [steps_eq, obj_eq, show MAX_TIMEZONE = 172800 from rfl, far]
  by_cases f : (decide (172800 < jan.gmtoff ∨ jan.gmtoff < -172800) = true ∨ decide (172800 < jul.gmtoff ∨ jul.gmtoff < -172800) = true)
  · rw [if_pos f, if_pos f]; rfl
  rw [if_neg f, if_neg f]
  by_cases h : jul.gmtoff < jan.gmtoff
  · simp only [if_pos h, if_pos (show -jan.gmtoff < -jul.gmtoff by omega)]
    simp only [show (if -jan.gmtoff ≠ -jul.gmtoff then (1 : Int) else 0) = (if jul.gmtoff = jan.gmtoff then 0 else 1) by rw [if_pos (by omega), if_neg (by omega)]]
    generalize all W [.addInt m "timezone" (-jul.gmtoff), .addInt m "altzone" (-jan.gmtoff), .addInt m "daylight" (if jul.gmtoff = jan.gmtoff then 0 else 1)] (true, s) = k
    obtain ⟨_ | _, s⟩ := k
    · rfl
    · rw [if_neg (show ¬ (!true) = true by decide), if_neg (show ¬ true = false by decide)]
      split
      · rfl
      · split
        · rfl
        · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
  · simp only [if_neg h, if_neg (show ¬ -jan.gmtoff < -jul.gmtoff by omega)]
    simp only [show (if -jan.gmtoff ≠ -jul.gmtoff then (1 : Int) else 0) = (if jan.gmtoff = jul.gmtoff then 0 else 1) by
        by_cases e : jan.gmtoff = jul.gmtoff
        · rw [if_neg (by omega), if_pos e]
        · rw [if_pos (by omega), if_neg e]]
    generalize all W [.addInt m "timezone" (-jan.gmtoff), .addInt m "altzone" (-jul.gmtoff), .addInt m "daylight" (if jan.gmtoff = jul.gmtoff then 0 else 1)] (true, s) = k
    obtain ⟨_ | _, s⟩ := k
    · rfl
    · rw [if_neg (show ¬ (!true) = true by decide), if_neg (show ¬ true = false by decide)]
      split
      · rfl
      · split
        · rfl
        · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
theorem initZone_eq (W : World S) (m : Obj) (s : S) : initTimezone W m s = ZoneSays W m s := by
  unfold initTimezone ZoneSays getGmtoff
  simp only [zones_eq]
  rfl
theorem tzset_eq (W : World S) (s : S) : tzset W s = TzsetSays W s := by
  unfold tzset TzsetSays
  simp only [initZone_eq, obj_eq, act_eq, NONE]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i e; rw [if_pos (Decidable.not_not.1 e)]
theorem rest_eq (W : World (St S)) (m : Obj) (s : St S) : execRest W m s = Rest W m s := by
  obtain ⟨ask, chars⟩ := W
  unfold execRest Rest
  dsimp only [obj_eq]
  by_cases a : (ask (.addInt m "_STRUCT_TM_ITEMS" 11) s).1.r ≠ 0
  · rw [if_pos a, if_pos a]
  · rw [if_neg a, if_neg a]
    generalize gives (World.mk ask chars) .newType _ = t
    obtain ⟨t, s⟩ := t
    by_cases z : t = 0
    · subst z; rfl
    · rw [if_neg z, if_neg z]; rfl
theorem exec_eq (W : World (St S)) (m : Obj) (s : St S) : exec W m s = ExecSays W m s := by
  unfold exec ExecSays
  simp only [initZone_eq, act_eq, steps_eq, rest_eq, List.map]
  split
  · rfl
  · generalize all W _ _ = k
    obtain ⟨_ | _, s⟩ := k <;> rfl
theorem clear_eq (W : World (St S)) (m : Obj) (s : St S) : clear W m s = (0, ClearSays W m s) := by
  unfold clear ClearSays
  simp only [act_eq]
  by_cases h : (does W [.moduleState m] s).type = 0 <;> simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]

theorem law : Law (fns : Fns S) where
  tuple := tuple_eq
  seconds := seconds_eq
  gmtime := gmtime_eq
  localtime := localtime_eq
  fromTuple := fromTuple_eq
  check := check_eq
  grow W f t b n s h := grow_eq W f t 63 b n s (by omega)
  strftime := strftime_eq
  strptime _ _ _ := rfl
  asctimeOf := asctimeOf_eq
  asctime := asctime_eq
  ctime := ctime_eq
  mktime := mktime_eq
  zone n p := by show getZone n p = _; unfold getZone; cases p.zone <;> rfl
  gmtoff _ _ := rfl
  initZone := initZone_eq
  tzset := tzset_eq
  exec := exec_eq
  clear := clear_eq
  free W m s := by show (clear W m s).2 = _; rw [clear_eq]
  init _ _ := rfl

end PyLean.CoreLibs.Tmk
