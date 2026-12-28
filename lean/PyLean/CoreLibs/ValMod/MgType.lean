import PyLean.CoreLibs.ValMod.LinesLaws
import PyLean.CoreLibs.ValMod.CkLaws3
import PyLean.CoreLibs.EmailMod.MsgOne
import PyLean.CoreLibs.EmailMod.MsgTwo

/-!
`_splitparam`, `get_content_type`, `get_content_maintype`, `get_content_subtype` and `get_content_disposition` for a message with actual headers: Lib/email/message.py:29-37, 608-648, 973-983

A message here is the list of its headers, names and values that are texts, and its default type. `get` gives the value of the first header with the name, without regard to case. That is the policy `compat32`, which gives a value as it is unless it has surrogates; a value with surrogates (undecoded bytes) is outside.
-/

namespace PyLean.CoreLibs.ValMod.Mg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### What the words of a statement mean -/

/-- `a` is what stands before the first `c` of `t`, and `b` what stands after it, or nothing if there is no `c`. -/
def Cut (c : Nat) (t a : T) (b : Option T) : Prop := (c ∉ t ∧ a = t ∧ b = none) ∨ ∃ r, t = a ++ c :: r ∧ c ∉ a ∧ b = some r
/-- `v` is `t` without the white space before and after it. -/
def Trim (t v : T) : Prop := ∃ a b, t = a ++ (v ++ b) ∧ (∀ c ∈ a, isSpace c = true) ∧ (∀ c ∈ b, isSpace c = true) ∧ (∀ c, v.head? = some c → isSpace c = false) ∧ ∀ c, v.getLast? = some c → isSpace c = false
theorem trim_ex (t : T) : Trim t (strip t) := by
  have h1 : t.takeWhile isSpace ++ t.dropWhile isSpace = t := List.takeWhile_append_dropWhile
  unfold strip rstrip lstrip
  generalize hu : t.dropWhile isSpace = u at h1
  have hh : ∀ c, u.head? = some c → isSpace c = false := by rw [← hu]; exact Wo.dropW_head _ t
  have h2 : u.reverse.takeWhile isSpace ++ u.reverse.dropWhile isSpace = u.reverse := List.takeWhile_append_dropWhile
  have h3 : (u.reverse.dropWhile isSpace).reverse ++ (u.reverse.takeWhile isSpace).reverse = u := by rw [← List.reverse_append, h2, List.reverse_reverse]
  refine ⟨t.takeWhile isSpace, (u.reverse.takeWhile isSpace).reverse, by rw [h3, h1], Wo.takeW_all _ t, fun c hc => Wo.takeW_all _ _ c (List.mem_reverse.1 hc), fun c hc => ?_, fun c hc => ?_⟩
  · refine hh c ?_
    rw [← h3]
    cases hq : (u.reverse.dropWhile isSpace).reverse with
    | nil => rw [hq] at hc; cases hc
    | cons a l => rw [hq] at hc; exact hc
  · rw [List.getLast?_reverse] at hc
    exact Wo.dropW_head _ _ c hc
theorem trim_one {t v : T} (h : Trim t v) : v = strip t := by
  obtain ⟨a, b, h0, ha, hb, h1, h2⟩ := h
  unfold strip rstrip lstrip
  cases v with
  | nil =>
    have h3 : t.dropWhile isSpace = [] := by
      rw [← List.append_nil t]
      exact (Wo.dropW_split isSpace t [] (fun c hc => by
        rw [h0] at hc; rcases List.mem_append.1 hc with h | h
        · exact ha c h
        · exact hb c (by simpa using h)) (by simp)).1
    rw [h3]; rfl
  | cons c r =>
    have h3 : t.dropWhile isSpace = (c :: r) ++ b := by rw [h0]; exact (Wo.dropW_split isSpace a _ ha (fun d hd => h1 d (by simpa using hd))).1
    have h4 : (b.reverse ++ (c :: r).reverse).dropWhile isSpace = (c :: r).reverse := (Wo.dropW_split isSpace b.reverse _ (fun d hd => hb d (List.mem_reverse.1 hd)) (fun d hd => h2 d (by rw [List.head?_reverse] at hd; exact hd))).1
    rw [h3, List.reverse_append, h4, List.reverse_reverse]
def headOf (c : Nat) (t : T) : T := t.takeWhile (· ≠ c)
def tailOf (c : Nat) (t : T) : Option T := if c ∈ t then some (t.dropWhile (· ≠ c)).tail else none
theorem tw_all {c : Nat} {t : T} (h : c ∉ t) : t.takeWhile (· ≠ c) = t := by
  have := (Wo.dropW_split (· ≠ c) t [] (fun d hd => by simp; rintro rfl; exact h hd) (by simp)).2
  rwa [List.append_nil] at this
theorem cut_at {c : Nat} {t : T} (h : c ∈ t) : ∃ a r, t = a ++ c :: r ∧ c ∉ a := by
  induction t with
  | nil => cases h
  | cons d t ih =>
    by_cases hd : c = d
    · subst hd; exact ⟨[], t, rfl, by simp⟩
    · obtain ⟨a, r, h1, h2⟩ := ih (by simpa [hd] using h)
      exact ⟨d :: a, r, by rw [h1]; rfl, by simp [hd, h2]⟩
theorem cut_one {c : Nat} {t a : T} {b : Option T} (h : Cut c t a b) : a = headOf c t ∧ b = tailOf c t := by
  unfold headOf tailOf
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨r, rfl, h1, rfl⟩
  · rw [ite_eq_right h1]
    exact ⟨(tw_all h1).symm, rfl⟩
  · have hs := Wo.dropW_split (· ≠ c) a (c :: r) (fun d hd => by simp; rintro rfl; exact h1 hd) (by simp)
    rw [ite_eq_left (by simp), hs.1, hs.2]; exact ⟨rfl, rfl⟩
theorem cut_ex (c : Nat) (t : T) : Cut c t (headOf c t) (tailOf c t) := by
  unfold headOf tailOf
  by_cases h : c ∈ t
  · obtain ⟨a, r, rfl, ha⟩ := cut_at h
    have hs := Wo.dropW_split (· ≠ c) a (c :: r) (fun d hd => by simp; rintro rfl; exact ha hd) (by simp)
    rw [ite_eq_left h, hs.1, hs.2]; exact .inr ⟨r, rfl, ha, rfl⟩
  · rw [ite_eq_right h]
    exact .inl ⟨h, tw_all h, rfl⟩

/-! ### The world -/

structure Msg where
  heads : List (T × T)
  dflt : T
def named (n : T) (p : T × T) : Bool := lower p.1 == n
def Msg.get (m : Msg) (n : T) : Option T := (m.heads.find? (named (lower n))).map (·.2)
def orV' (o : Option T) (d : V) : V := match o with | some t => .str t | none => d
def mgT (m : Msg) (n : String) (a : List V) : Option (M Unit V V) := match n, a with
  | "object()", [] => some (pure (.name "missing"))
  | "_.get(_, _)", [.name "self", .str n, d] => some (pure (orV' (m.get n) d))
  | "_.get(_)", [.name "self", .str n] => some (pure (orV' (m.get n) .none))
  | "_.get_default_type()", [.name "self"] => some (pure (.str m.dflt))
  | "_.partition(_)", [.str t, .str [c]] => some (pure (match tailOf c t with | some r => .tup [.str (headOf c t), .str [c], .str r] | none => .tup [.str t, .str [], .str []]))
  | "_.split(_)", [.str t, .str [c]] => some (pure (.lst ((fields c t).map .str)))
  | n, a => txt n a
def cntV (n : String) (a : List V) : M Unit V Int := match n, a with
  | "_.count(_)", [.str t, .str [c]] => pure (t.count c)
  | n, a => numV n a
def wM (l : Tbl Unit) : World Unit V := { vW l cmps with
  same := fun a b => match a, b with | .name a, .name b => a == b | _, _ => false
  text := fun v => match v with | .str t => pure t | _ => unmodelled
  num := cntV
  triple := fun v => match v with | .tup [a, b, c] => pure (a, b, c) | _ => unmodelled }
/-- `_splitparam(x)` and `self.get_content_type()` are the bodies. -/
def Wt0 (m : Msg) : World Unit V := wM (mgT m)
def Wt1 (m : Msg) : World Unit V := wM fun n a => match n, a with | "_splitparam(_)", [v] => some (splitParam (Wt0 m) v) | n, a => mgT m n a
def Wt2 (m : Msg) : World Unit V := wM fun n a => match n, a with | "_.get_content_type()", [v] => some (contentType (Wt1 m) v) | n, a => mgT m n a
def self' : V := .name "self"
def spv (t : T) : V := match tailOf 59 t with | some r => .tup [.str (strip (headOf 59 t)), .str (strip r)] | none => .tup [.str (strip t), .none]
theorem split_v (m : Msg) (t : T) : splitParam (Wt0 m) (.str t) () = (.ok (spv t), ()) := by
  have a0 : (Wt0 m).text (.str t) () = (.ok t, ()) := rfl
  have a1 : (Wt0 m).call "_.partition(_)" [(Wt0 m).str t, (Wt0 m).s ";"] () = (.ok (match tailOf 59 t with | some r => .tup [.str (headOf 59 t), .str [59], .str r] | none => .tup [.str t, .str [], .str []]), ()) := rfl
  unfold splitParam spv
  simp only [bind_run, a0, a1]
  cases tailOf 59 t <;> rfl
def leadL (v : T) : T := lower (strip (headOf 59 v))
theorem main_v (m : Msg) (t : T) : mainValue (Wt1 m) (.str t) () = (.ok (.str (leadL t)), ()) := by
  have a1 : (Wt1 m).call "_splitparam(_)" [.str t] () = (.ok (spv t), ()) := split_v m t
  unfold mainValue leadL
  simp only [bind_run, a1]
  have h := cut_ex 59 t
  unfold spv
  cases ht : tailOf 59 t with
  | some r => rfl
  | none =>
    rw [ht] at h
    rcases h with ⟨_, h, _⟩ | ⟨_, _, _, h⟩
    · rw [h]; rfl
    · cases h
def typeOf (m : Msg) : T := match m.get (cs "content-type") with | none => m.dflt | some v => if (leadL v).count 47 = 1 then leadL v else cs "text/plain"
theorem type_v (m : Msg) : contentType (Wt1 m) self' () = (.ok (.str (typeOf m)), ()) := by
  have a1 : (Wt1 m).call "object()" [] () = (.ok (.name "missing"), ()) := rfl
  have a2 : (Wt1 m).call "_.get(_, _)" [self', (Wt1 m).s "content-type", .name "missing"] () = (.ok (orV' (m.get (cs "content-type")) (.name "missing")), ()) := rfl
  have a3 : ∀ t : T, (Wt1 m).num "_.count(_)" [.str t, (Wt1 m).s "/"] () = (.ok ((t.count 47 : Nat) : Int), ()) := fun _ => rfl
  unfold contentType typeOf
  simp only [bind_run, a1, a2]
  cases m.get (cs "content-type") with
  | none => rfl
  | some v =>
    have h : (Wt1 m).same (.str v) (.name "missing") = false := rfl
    simp only [show orV' (some v) (.name "missing") = .str v from rfl, h, Bool.false_eq_true, ite_false, bind_run, main_v, a3]
    by_cases hc : (leadL v).count 47 = 1
    · rw [ite_eq_left hc, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right hc, ite_eq_left (by omega)]; rfl
theorem part_v (m : Msg) (i : Int) : typePart (Wt2 m) i self' () = (itemV (.lst ((fields 47 (typeOf m)).map .str)) i : M Unit V V) () := by
  have a1 : (Wt2 m).call "_.get_content_type()" [self'] () = (.ok (.str (typeOf m)), ()) := type_v m
  unfold typePart
  simp only [bind_run, a1]; rfl
def dispO (m : Msg) : V := match m.get (cs "content-disposition") with | none => .none | some v => .str (leadL v)
theorem disp_v (m : Msg) : disposition (Wt1 m) self' () = (.ok (dispO m), ()) := by
  have a2 : (Wt1 m).call "_.get(_)" [self', (Wt1 m).s "content-disposition"] () = (.ok (orV' (m.get (cs "content-disposition")) .none), ()) := rfl
  unfold disposition dispO
  simp only [bind_run, a2]
  cases m.get (cs "content-disposition") with
  | none => rfl
  | some v =>
    have h : (Wt1 m).isNone (.str v) = false := rfl
    simp only [show orV' (some v) .none = .str v from rfl, h, Bool.false_eq_true, ite_false, main_v]

/-! ### The statement -/

def out (m : M Unit V V) : Except V V := (m ()).1
/-- `v` is the value of the first header with the name `n` (lower case). -/
def Has (m : Msg) (n v : T) : Prop := ∃ l h r, m.heads = l ++ (h, v) :: r ∧ lower h = n ∧ ∀ p ∈ l, lower p.1 ≠ n
def Lacks (m : Msg) (n : T) : Prop := ∀ p ∈ m.heads, lower p.1 ≠ n
theorem has_get {m : Msg} {n v : T} (hn : lower n = n) (h : Has m n v) : m.get n = some v := by
  obtain ⟨l, h, r, h1, h2, h3⟩ := h
  unfold Msg.get
  rw [hn, h1, List.find?_append, List.find?_eq_none.2 (fun p hp => by simpa [named] using h3 p hp)]
  simp [named, h2]
theorem lacks_get {m : Msg} {n : T} (hn : lower n = n) (h : Lacks m n) : m.get n = none := by
  unfold Msg.get
  rw [hn, List.find?_eq_none.2 (fun p hp => by simpa [named] using h p hp)]; rfl
/-- The text before the first semicolon, without the white space around it, in lower case -/
def Lead (v w : T) : Prop := ∃ a b p, Cut 59 v a b ∧ Trim a p ∧ w = lower p
theorem lead_iff (v w : T) : Lead v w ↔ w = leadL v := by
  constructor
  · rintro ⟨a, b, p, h1, h2, rfl⟩; rw [trim_one h2, (cut_one h1).1]; rfl
  · rintro rfl; exact ⟨_, _, _, cut_ex 59 v, trim_ex _, rfl⟩
/-- The part before the first semicolon and the rest, both without the white space around them; None for the rest if there is no semicolon -/
def SplitLaw (f : T → Except V V) : Prop := ∀ t a b, Cut 59 t a b → ∃ p, Trim a p ∧ (b = none → f t = .ok (.tup [.str p, .none])) ∧ ∀ r, b = some r → ∃ q, Trim r q ∧ f t = .ok (.tup [.str p, .str q])
/-- Without the header the default type; else what the header begins with, if it has one slash; else text/plain -/
def TypeLaw (f : Msg → Except V V) : Prop := ∀ m,
  (Lacks m (cs "content-type") → f m = .ok (.str m.dflt)) ∧
  ∀ v w, Has m (cs "content-type") v → Lead v w → (w.count 47 = 1 → f m = .ok (.str w)) ∧ (w.count 47 ≠ 1 → f m = .ok (.str (cs "text/plain")))
/-- `t` is the type: its text before the first slash is the main type; the text between that slash and the next one, or the end, is the subtype, and there is an IndexError without a slash, which only a default type can lack. -/
def MainLaw (ty f : Msg → Except V V) : Prop := ∀ m t a b, ty m = .ok (.str t) → Cut 47 t a b → f m = .ok (.str a)
def SubLaw (ty f : Msg → Except V V) : Prop := ∀ m t a b, ty m = .ok (.str t) → Cut 47 t a b →
  (b = none → f m = .error (bad "IndexError" "list index out of range")) ∧ ∀ r s q, b = some r → Cut 47 r s q → f m = .ok (.str s)
/-- None without the header; else what the header begins with -/
def DispLaw (f : Msg → Except V V) : Prop := ∀ m, (Lacks m (cs "content-disposition") → f m = .ok .none) ∧ ∀ v w, Has m (cs "content-disposition") v → Lead v w → f m = .ok (.str w)
def splitF (t : T) : Except V V := out (splitParam (Wt0 ⟨[], []⟩) (.str t))
def typeF (m : Msg) : Except V V := out (contentType (Wt1 m) self')
def mainF (m : Msg) : Except V V := out (typePart (Wt2 m) 0 self')
def subF (m : Msg) : Except V V := out (typePart (Wt2 m) 1 self')
def dispF (m : Msg) : Except V V := out (disposition (Wt1 m) self')
def TypeValues : Prop := SplitLaw splitF ∧ TypeLaw typeF ∧ MainLaw typeF mainF ∧ SubLaw typeF subF ∧ DispLaw dispF ∧
  -- what the statement speaks of is there once
  (∀ c t, ∃ a b, Cut c t a b ∧ ∀ a' b', Cut c t a' b' → a' = a ∧ b' = b) ∧ (∀ t, ∃ v, Trim t v ∧ ∀ v', Trim t v' → v' = v) ∧ ∀ (m : Msg) n, lower n = n → Lacks m n ∨ ∃ v, Has m n v
theorem fields_cut {c : Nat} {t a : T} {b : Option T} (h : Cut c t a b) : fields c t = a :: (match b with | none => [] | some r => fields c r) := by
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨r, rfl, h1, rfl⟩
  · exact Ja.fields_one c _ h1
  · exact Ja.fields_app c _ _ h1
theorem typeValues_proven : TypeValues := by
  refine ⟨fun t a b h => ?_, fun m => ⟨fun h => ?_, fun v w h hw => ?_⟩, fun m t a b ht h => ?_, fun m t a b ht h => ⟨?_, ?_⟩, fun m => ⟨fun h => ?_, fun v w h hw => ?_⟩, fun c t => ⟨_, _, cut_ex c t, fun _ _ h => cut_one h⟩, fun t => ⟨_, trim_ex t, fun _ h => trim_one h⟩, fun m n hn => ?_⟩
  · refine ⟨_, trim_ex a, ?_, ?_⟩
    · rintro rfl
      unfold splitF out; rw [split_v]; unfold spv; rw [← (cut_one h).2]
      rcases h with ⟨_, rfl, _⟩ | ⟨_, _, _, h⟩
      · rfl
      · cases h
    · rintro r rfl
      refine ⟨_, trim_ex r, ?_⟩
      unfold splitF out; rw [split_v]; unfold spv; rw [← (cut_one h).2, ← (cut_one h).1]
  · unfold typeF out; rw [type_v]; unfold typeOf; rw [lacks_get (by decide) h]
  · unfold typeF out; rw [type_v]; unfold typeOf; rw [has_get (by decide) h, (lead_iff v w).1 hw]
    exact ⟨fun h => by dsimp only; rw [ite_eq_left h], fun h => by dsimp only; rw [ite_eq_right h]⟩
  · have ht' : typeOf m = t := by unfold typeF out at ht; rw [type_v] at ht; injection ht with ht; injection ht
    unfold mainF out; rw [part_v, ht', fields_cut h]; rfl
  · have ht' : typeOf m = t := by unfold typeF out at ht; rw [type_v] at ht; injection ht with ht; injection ht
    rintro rfl
    unfold subF out; rw [part_v, ht', fields_cut h]; rfl
  · have ht' : typeOf m = t := by unfold typeF out at ht; rw [type_v] at ht; injection ht with ht; injection ht
    rintro r s q rfl hs
    unfold subF out; rw [part_v, ht', fields_cut h]; dsimp only; rw [fields_cut hs]; rfl
  · unfold dispF out; rw [disp_v]; unfold dispO; rw [lacks_get (by decide) h]
  · unfold dispF out; rw [disp_v]; unfold dispO; rw [has_get (by decide) h, (lead_iff v w).1 hw]
  · by_cases h : Lacks m n
    · exact .inl h
    · right
      unfold Lacks at h
      generalize hh : m.heads = l at h
      unfold Has; rw [hh]; clear hh
      induction l with
      | nil => exact absurd (by simp) h
      | cons p l ih =>
        by_cases hp : lower p.1 = n
        · exact ⟨p.2, [], p.1, l, rfl, hp, by simp⟩
        · obtain ⟨v, a, x, r, h1, h2, h3⟩ := ih (fun h' => h (by intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exacts [hp, h' q hq]))
          exact ⟨v, p :: a, x, r, by rw [h1]; rfl, h2, by intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exacts [hp, h3 q hq]⟩

/-! ### Wrong functions -/

def textOf (r : Except V V) : Option (List T) := match r with | .ok (.str t) => some [t] | .ok (.tup [.str a, .str b]) => some [a, b] | .ok (.tup [.str a, .none]) => some [a, cs "None"] | .ok .none => some [] | _ => none
theorem splitF_eq {f : T → Except V V} (h : SplitLaw f) (t : T) : f t = .ok (spv t) := by
  obtain ⟨p, h1, h2, h3⟩ := h t _ _ (cut_ex 59 t)
  unfold spv
  cases ht : tailOf 59 t with
  | none => rw [h2 ht, trim_one h1]
            have hc := cut_ex 59 t; rw [ht] at hc
            rcases hc with ⟨_, h, _⟩ | ⟨_, _, _, h⟩
            · rw [h]
            · cases h
  | some r => obtain ⟨q, h4, h5⟩ := h3 r ht; rw [h5, trim_one h1, trim_one h4]
theorem split_no (g : T → V) (t : T) (h : textOf (.ok (g t)) ≠ textOf (.ok (spv t))) : ¬SplitLaw fun t => .ok (g t) := fun hf => h (by rw [splitF_eq hf t])
/-- The last semicolon -/
theorem split_w1 : ¬SplitLaw fun t => .ok (match tailOf 59 t.reverse with | some r => .tup [.str (strip r.reverse), .str (strip (headOf 59 t.reverse).reverse)] | none => .tup [.str (strip t), .none]) := split_no _ (cs "a;b;c") (by decide)
/-- The white space stays before the semicolon. -/
theorem split_w2 : ¬SplitLaw fun t => .ok (match tailOf 59 t with | some r => .tup [.str (headOf 59 t), .str (strip r)] | none => .tup [.str (strip t), .none]) := split_no _ (cs "a ;b") (by decide)
/-- An empty text and not None without a semicolon -/
theorem split_w3 : ¬SplitLaw fun t => .ok (.tup [.str (strip (headOf 59 t)), .str (strip ((tailOf 59 t).getD []))]) := split_no _ (cs "a") (by decide)
def ct (v : String) : Msg := ⟨[(cs "Subject", cs "x"), (cs "Content-Type", cs v)], cs "text/plain"⟩
theorem typeF_eq {f : Msg → Except V V} (h : TypeLaw f) (m : Msg) : f m = .ok (.str (typeOf m)) := by
  rcases typeValues_proven.2.2.2.2.2.2.2 m (cs "content-type") (by decide) with h1 | ⟨v, h1⟩
  · rw [(h m).1 h1]; unfold typeOf; rw [lacks_get (by decide) h1]
  · have h2 := (h m).2 v _ h1 ((lead_iff v _).2 rfl)
    unfold typeOf; rw [has_get (by decide) h1]; dsimp only
    by_cases hc : (leadL v).count 47 = 1
    · rw [ite_eq_left hc]; exact h2.1 hc
    · rw [ite_eq_right hc]; exact h2.2 hc
theorem type_no (g : Msg → T) (m : Msg) (h : g m ≠ typeOf m) : ¬TypeLaw fun m => .ok (.str (g m)) := fun hf => h (by have := typeF_eq hf m; injection this with this; injection this)
def typeBy (g : T → T) (m : Msg) : T := match m.get (cs "content-type") with | none => m.dflt | some v => g v
/-- The case stays. -/
theorem type_w1 : ¬TypeLaw fun m => .ok (.str (typeBy (fun v => if (headOf 59 v).count 47 = 1 then strip (headOf 59 v) else cs "text/plain") m)) := type_no _ (ct "Text/HTML; a=b") (by decide)
/-- Any number of slashes -/
theorem type_w2 : ¬TypeLaw fun m => .ok (.str (typeBy (fun v => if (leadL v).contains 47 = true then leadL v else cs "text/plain") m)) := type_no _ (ct "a/b/c") (by decide)
/-- The default type, and not text/plain, for a header that is no type -/
theorem type_w3 : ¬TypeLaw fun m => .ok (.str (typeBy (fun v => if (leadL v).count 47 = 1 then leadL v else m.dflt) m)) := type_no _ ⟨[(cs "content-type", cs "html")], cs "message/rfc822"⟩ (by decide)
/-- The parameters stay. -/
theorem type_w4 : ¬TypeLaw fun m => .ok (.str (typeBy (fun v => if (lower (strip v)).count 47 = 1 then lower (strip v) else cs "text/plain") m)) := type_no _ (ct "text/html; a=b") (by decide)
/-- The name of the header with its case -/
theorem type_w5 : ¬TypeLaw fun m => .ok (.str (match m.heads.find? (fun p => p.1 == cs "Content-Type") with | none => m.dflt | some p => if (leadL p.2).count 47 = 1 then leadL p.2 else cs "text/plain")) := type_no _ ⟨[(cs "content-type", cs "text/html")], cs "text/plain"⟩ (by decide)
theorem main_no (g : T → T) (m : Msg) (h : g (typeOf m) ≠ headOf 47 (typeOf m)) : ¬MainLaw typeF fun m => .ok (.str (g (typeOf m))) := fun hf => h (by
  have := hf m (typeOf m) _ _ (by unfold typeF out; rw [type_v]) (cut_ex 47 _); injection this with this; injection this)
theorem main_w1 : ¬MainLaw typeF fun m => .ok (.str (typeOf m)) := main_no id (ct "text/html") (by decide)
/-- The subtype -/
theorem main_w2 : ¬MainLaw typeF fun m => .ok (.str ((tailOf 47 (typeOf m)).getD [])) := main_no (fun t => (tailOf 47 t).getD []) (ct "text/html") (by decide)
/-- Without its last character, the slash or not -/
theorem main_w3 : ¬MainLaw typeF fun m => .ok (.str ((headOf 47 (typeOf m)).dropLast)) := main_no (fun t => (headOf 47 t).dropLast) (ct "text/html") (by decide)
theorem sub_no (g : T → Except V V) (m : Msg) (r : T) (hr : tailOf 47 (typeOf m) = some r) (h : textOf (g (typeOf m)) ≠ some [headOf 47 r]) : ¬SubLaw typeF fun m => g (typeOf m) := fun hf => h (by
  have := (hf m (typeOf m) _ _ (by unfold typeF out; rw [type_v]) (cut_ex 47 _)).2 r _ _ hr (cut_ex 47 r); exact congrArg textOf this)
/-- All after the first slash; only a default type shows it. -/
theorem sub_w1 : ¬SubLaw typeF fun m => .ok (.str ((tailOf 47 (typeOf m)).getD [])) := sub_no (fun t => .ok (.str ((tailOf 47 t).getD []))) ⟨[], cs "a/b/c"⟩ (cs "b/c") (by decide) (by decide)
theorem sub_w2 : ¬SubLaw typeF fun m => .ok (.str (headOf 47 (typeOf m))) := sub_no (fun t => .ok (.str (headOf 47 t))) (ct "text/html") (cs "html") (by decide) (by decide)
/-- An empty text, and no error, without a slash -/
theorem sub_w3 : ¬SubLaw typeF fun m => .ok (.str (headOf 47 ((tailOf 47 (typeOf m)).getD []))) := by
  intro hf
  have := (hf ⟨[], cs "a"⟩ (cs "a") _ _ (by unfold typeF out; rw [type_v]; rfl) (cut_ex 47 _)).1 (by decide)
  cases this
theorem dispF_eq {f : Msg → Except V V} (h : DispLaw f) (m : Msg) : f m = .ok (dispO m) := by
  rcases typeValues_proven.2.2.2.2.2.2.2 m (cs "content-disposition") (by decide) with h1 | ⟨v, h1⟩
  · rw [(h m).1 h1]; unfold dispO; rw [lacks_get (by decide) h1]
  · rw [(h m).2 v _ h1 ((lead_iff v _).2 rfl)]; unfold dispO; rw [has_get (by decide) h1]
theorem disp_no (g : Msg → V) (m : Msg) (h : textOf (.ok (g m)) ≠ textOf (.ok (dispO m))) : ¬DispLaw fun m => .ok (g m) := fun hf => h (by rw [dispF_eq hf m])
def cd (v : String) : Msg := ⟨[(cs "Content-Disposition", cs v)], cs "text/plain"⟩
/-- With the parameters -/
theorem disp_w1 : ¬DispLaw fun m => .ok (match m.get (cs "content-disposition") with | none => .none | some v => .str (lower (strip v))) := disp_no _ (cd "inline; a=b") (by decide)
theorem disp_w2 : ¬DispLaw fun m => .ok (match m.get (cs "content-disposition") with | none => .none | some v => .str (strip (headOf 59 v))) := disp_no _ (cd "INLINE") (by decide)
/-- An empty text without the header -/
theorem disp_w3 : ¬DispLaw fun m => .ok (.str (leadL ((m.get (cs "content-disposition")).getD []))) := disp_no _ ⟨[], []⟩ (by decide)
/-- None for an empty value too -/
theorem disp_w4 : ¬DispLaw fun m => .ok (match m.get (cs "content-disposition") with | none => .none | some v => if leadL v = [] then .none else .str (leadL v)) := disp_no _ (cd "") (by decide)
end PyLean.CoreLibs.ValMod.Mg
