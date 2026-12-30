import PyLean.TextLibs.Sx.GenWrong
import PyLean.TextLibs.Sx.Expat

/-! Lib/platform.py: _comparable_version (:142-153) and libc_ver (:158-254), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### _comparable_version -/
def digitC (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)
/-- `._+-` -/
def sepC (c : Nat) : Bool := decide (c = 46 ∨ c = 95 ∨ c = 43 ∨ c = 45)
def otherC (c : Nat) : Bool := !digitC c && !sepC c
theorem digit_sep {c} (h : digitC c = true) : sepC c = false := by simp only [digitC, sepC, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
theorem other_sep {c} (h : otherC c = true) : sepC c = false := by simp only [otherC, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
/-- What `component_re.split(version)` gives, without the separators and the empty texts, which `v not in '._+-'` leaves out: the runs of digits and the runs of what is neither digit nor separator -/
def partN : Nat → T → List T
  | 0, _ => []
  | n + 1, t => match t.dropWhile sepC with
    | [] => []
    | c :: r => if digitC c = true then (c :: r).takeWhile digitC :: partN n ((c :: r).dropWhile digitC) else (c :: r).takeWhile otherC :: partN n ((c :: r).dropWhile otherC)
/-- l has the longest runs of t in their order, with separators only between them. -/
def Cuts : List T → T → Prop
  | [], t => ∀ c ∈ t, sepC c = true
  | u :: l, t => ∃ a r, t = a ++ (u ++ r) ∧ (∀ c ∈ a, sepC c = true) ∧ u ≠ [] ∧ (((∀ c ∈ u, digitC c = true) ∧ Xs.Stops digitC r) ∨ ((∀ c ∈ u, otherC c = true) ∧ Xs.Stops otherC r)) ∧ Cuts l r
theorem cuts_at : ∀ n t l, t.length < n → (Cuts l t ↔ l = partN n t)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, t, l, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := run_has sepC t
    unfold partN; rw [(run_split sepC ha hb).2]
    have free : ∀ {u r : T}, (((∀ c ∈ u, digitC c = true) ∧ Xs.Stops digitC r) ∨ ((∀ c ∈ u, otherC c = true) ∧ Xs.Stops otherC r)) → ∀ c ∈ u, sepC c = false := by
      rintro u r (⟨q, _⟩ | ⟨q, _⟩) c hc
      · exact digit_sep (q c hc)
      · exact other_sep (q c hc)
    cases b with
    | nil =>
      simp only [List.append_nil]
      cases l with
      | nil => exact ⟨fun _ => rfl, fun _ => ha⟩
      | cons u l =>
        refine ⟨fun ⟨a', r, e, _, hu, hn, _⟩ => ?_, fun e => by cases e⟩
        obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hu
        have := ha c (by rw [e]; simp); rw [free hn c (by simp)] at this; cases this
    | cons c b =>
      have hc : sepC c = false := hb c rfl
      have key : ∀ p : Nat → Bool, p c = true → (p = digitC ∨ p = otherC) → (Cuts l (a ++ c :: b) ↔ l = (c :: b).takeWhile p :: partN n ((c :: b).dropWhile p)) := by
        intro p pc hp
        obtain ⟨u, r, e, hu, hr⟩ := run_has p (c :: b)
        rw [e, (run_split p hu hr).1, (run_split p hu hr).2]
        have une : u ≠ [] := by rintro rfl; have := hr c (by rw [List.nil_append] at e; rw [← e]; rfl); simp [pc] at this
        have len : r.length < n := by
          have h1 : (c :: b).length = u.length + r.length := by rw [e, List.length_append]
          have h2 : 0 < u.length := List.length_pos_iff.2 une
          rw [List.length_append, h1] at h; omega
        have ih := cuts_at n r
        cases l with
        | nil => exact ⟨fun q => absurd (q c (by rw [← e]; simp)) (by rw [hc]; decide), fun e => by cases e⟩
        | cons u' l =>
          constructor
          · rintro ⟨a', r', e', ha', hu', hn', q⟩
            obtain ⟨d, v, rfl⟩ := List.exists_cons_of_ne_nil hu'
            have s1 := run_split sepC (b := d :: v ++ r') ha' (fun x hx => by cases hx; exact free hn' _ (by simp))
            rw [← e', ← e] at s1
            have s0 := run_split sepC (b := c :: b) ha hb
            rw [s0.1, s0.2] at s1
            have dc : c = d := by have := s1.2; simp only [List.cons_append, List.cons.injEq] at this; exact this.1
            have s2 : ∀ x ∈ d :: v, p x = true := by
              rcases hn' with ⟨k, _⟩ | ⟨k, _⟩ <;> rcases hp with rfl | rfl
              · exact k
              · have k1 := k d (by simp); rw [← dc] at k1; simp [otherC, k1] at pc
              · have k1 := k d (by simp); rw [← dc] at k1; simp [otherC, pc] at k1
              · exact k
            have s3 : Xs.Stops p r' := by
              rcases hn' with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rcases hp with rfl | rfl
              · exact k'
              · have k1 := k d (by simp); rw [← dc] at k1; simp [otherC, k1] at pc
              · have k1 := k d (by simp); rw [← dc] at k1; simp [otherC, pc] at k1
              · exact k'
            have s4 := run_split p s2 s3
            rw [← s1.2, e, (run_split p hu hr).1, (run_split p hu hr).2] at s4
            rw [s4.1, ← (ih l len).1 (by rw [s4.2]; exact q)]
          · intro q; cases q
            refine ⟨a, r, rfl, ha, une, ?_, (ih _ len).2 rfl⟩
            rcases hp with rfl | rfl
            · exact .inl ⟨hu, hr⟩
            · exact .inr ⟨hu, hr⟩
      dsimp only
      by_cases dg : digitC c = true
      · rw [if_pos dg]; exact key digitC dg (.inl rfl)
      · rw [if_neg dg]; exact key otherC (by simp [otherC, dg, hc]) (.inr rfl)
def stages : List (T × Int) := [(cs "dev", 10), (cs "alpha", 20), (cs "a", 20), (cs "beta", 30), (cs "b", 30), (cs "c", 40), (cs "RC", 50), (cs "rc", 50), (cs "pl", 200), (cs "p", 200)]
/-- The stage of a part, and the part as a number or as a text -/
abbrev C := Int × (Int ⊕ T)
def rate (t : T) : C := match numberOf blankB t with | some i => (100, .inl i) | none => ((stages.lookup t).getD 0, .inr t)
def Rated (t : T) (c : C) : Prop := (∀ i, Number blankB t i → c = (100, .inl i)) ∧ ((∀ i, ¬Number blankB t i) → (∀ n, (t, n) ∈ stages → c = (n, .inr t)) ∧ ((∀ n, (t, n) ∉ stages) → c = (0, .inr t)))
theorem lookup_mem {t : T} {n : Int} : (t, n) ∈ stages ↔ stages.lookup t = some n := by
  unfold stages
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, List.lookup_cons, List.lookup_nil]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · intro h
    repeat' split at h
    all_goals first | (rename_i k; cases h; have := beq_iff_eq.1 k; subst this; simp) | cases h
theorem rated_iff {t c} : Rated t c ↔ c = rate t := by
  unfold Rated rate
  have nu : ∀ i, Number blankB t i ↔ numberOf blankB t = some i := fun _ => Po.number_iff blankB_plain
  simp only [nu, lookup_mem]
  cases h : numberOf blankB t with
  | some i => exact ⟨fun q => q.1 i rfl, fun q => ⟨fun j e => (by cases e; exact q), fun k => absurd rfl (k i)⟩⟩
  | none =>
    cases k : stages.lookup t with
    | some n => exact ⟨fun q => (q.2 (fun _ e => by cases e)).1 n rfl, fun q => ⟨fun _ e => (by cases e), fun _ => ⟨fun _ e => (by cases e; exact q), fun z => absurd rfl (z n)⟩⟩⟩
    | none => exact ⟨fun q => (q.2 (fun _ e => by cases e)).2 (fun _ e => by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => ⟨fun _ e => (by cases e), fun _ => q⟩⟩⟩
def comps (t : T) : List C := (partN (t.length + 1) t).map rate
def AllRated : List T → List C → Prop | [], l => l = [] | p :: ps, l => ∃ c r, l = c :: r ∧ Rated p c ∧ AllRated ps r
def Comps (t : T) (l : List C) : Prop := ∃ ps, Cuts ps t ∧ AllRated ps l
theorem all_rated : ∀ {ps l}, AllRated ps l ↔ l = ps.map rate
  | [], _ => Iff.rfl
  | p :: ps, l => ⟨fun ⟨c, r, e, a, b⟩ => (by rw [e, rated_iff.1 a, all_rated.1 b]; rfl), fun h => ⟨_, _, h, rated_iff.2 rfl, all_rated.2 rfl⟩⟩
theorem comps_iff {t l} : Comps t l ↔ l = comps t := by
  unfold Comps comps; simp only [cuts_at _ _ _ (Nat.lt_succ_self _), all_rated, exists_eq_left]
def codeV (c : C) : List V := [.int c.1, match c.2 with | .inl i => .int i | .inr t => .str t]
/-- Digits of another script, which int() takes too -/
def oddDigits (t : T) : Bool := t.any fun c => decide (128 ≤ c) && UnicodeObj.isDecimalDigit c
def bytesPattern : X := typeX (cs "cannot use a string pattern on a bytes-like object")
def noString (v : V) (s : S) : X := typeX (cs "expected string or bytes-like object, got '" ++ ((UnicodeObj.CodecsPy.cutUtf8 200 ((Im.nameOf v s).map Char.ofNat)).map Char.toNat ++ cs "'"))
def comparable (v : V) : M V := fun w s => (onSome (textIn v s) (fun t => if oddDigits t = true then raise badShape else return V.list ((comps t).flatMap codeV)) (if (rawOf v).isSome = true then raise bytesPattern else raise (noString v s)) : M V) w s
def ComparableAt (v : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (textIn v s) (fun t => (oddDigits t = true → y = (.error badShape, s)) ∧ (¬oddDigits t = true → ∀ l, Comps t l → y = (.ok (V.list (l.flatMap codeV)), s)))
  (((rawOf v).isSome = true → y = (.error bytesPattern, s)) ∧ (¬(rawOf v).isSome = true → y = (.error (noString v s), s)))
theorem comparable_iff {v w s y} : ComparableAt v w s y ↔ y = comparable v w s :=
  onSome_iff (w := w) (s := s) (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [comps_iff, forall_eq]; exact Iff.rfl)) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)

/-! ### `V(a) > V(b)` -/
def above (x y : C) : Bool := if x.1 = y.1 then (match x.2, y.2 with | .inl i, .inl j => decide (j < i) | .inr a, .inr b => decide (b < a) | _, _ => false) else decide (y.1 < x.1)
def later : List C → List C → Bool
  | [], _ => false
  | _ :: _, [] => true
  | x :: l, y :: m => if x = y then later l m else above x y
def Above (x y : C) : Prop := y.1 < x.1 ∨ (x.1 = y.1 ∧ ((∃ i j, x.2 = .inl i ∧ y.2 = .inl j ∧ j < i) ∨ ∃ a b, x.2 = .inr a ∧ y.2 = .inr b ∧ b < a))
/-- Behind what both have in common, l goes on and m does not, or the first of l is above that of m. -/
def Later (l m : List C) : Prop := ∃ p, (∃ x r, l = p ++ x :: r ∧ m = p) ∨ ∃ x y r r', l = p ++ x :: r ∧ m = p ++ y :: r' ∧ x ≠ y ∧ Above x y
theorem above_iff {x y} : Above x y ↔ above x y = true := by
  obtain ⟨a, x⟩ := x; obtain ⟨b, y⟩ := y
  unfold Above above
  by_cases h : a = b
  · subst h; cases x <;> cases y <;> simp
  · simp [h]
theorem later_iff : ∀ l m, Later l m ↔ later l m = true
  | [], m => by
    refine ⟨?_, fun h => by cases h⟩
    rintro ⟨p, ⟨x, r, e, _⟩ | ⟨x, y, r, r', e, _⟩⟩ <;> cases p <;> cases e
  | x :: l, [] => ⟨fun _ => rfl, fun _ => ⟨[], .inl ⟨x, l, rfl, rfl⟩⟩⟩
  | x :: l, y :: m => by
    unfold later
    by_cases h : x = y
    · subst h; rw [if_pos rfl, ← later_iff l m]
      constructor
      · rintro ⟨p, ⟨z, r, e, e'⟩ | ⟨z, z', r, r', e, e', n, q⟩⟩
        · cases p with
          | nil => cases e'
          | cons a p => cases e'; cases e; exact ⟨_, .inl ⟨z, r, rfl, rfl⟩⟩
        · cases p with
          | nil => cases e; cases e'; exact absurd rfl n
          | cons a p => cases e'; cases e; exact ⟨p, .inr ⟨z, z', r, r', rfl, rfl, n, q⟩⟩
      · rintro ⟨p, ⟨z, r, rfl, rfl⟩ | ⟨z, z', r, r', rfl, rfl, n, q⟩⟩
        · exact ⟨x :: m, .inl ⟨z, r, rfl, rfl⟩⟩
        · exact ⟨x :: p, .inr ⟨z, z', r, r', rfl, rfl, n, q⟩⟩
    · rw [if_neg h, ← above_iff]
      constructor
      · rintro ⟨p, ⟨z, r, e, e'⟩ | ⟨z, z', r, r', e, e', n, q⟩⟩
        · cases p with
          | nil => cases e'
          | cons a p => cases e'; cases e; exact absurd rfl h
        · cases p with
          | nil => cases e; cases e'; exact q
          | cons a p => cases e'; cases e; exact absurd rfl h
      · exact fun q => ⟨[], .inr ⟨x, y, l, m, rfl, rfl, h, q⟩⟩
def Higher (a b : T) : Prop := ∀ l m, Comps a l → Comps b m → Later l m
theorem higher_iff {a b} : Higher a b ↔ later (comps a) (comps b) = true := by unfold Higher; simp only [comps_iff, later_iff]; exact ⟨fun h => h _ _ rfl rfl, fun h _ _ e e' => by rw [e, e']; exact h⟩

/-! ### The search in the bytes (:195-202)
A match is one of five alternatives, in their order. A match is given with what stands behind it. -/
inductive Hit | init | glibc (v : T) | so (threads version : Option T) | musl (v : T) | muslSo (version : Option T)
  deriving DecidableEq
def wordB (c : Nat) : Bool := digitC c || (decide (65 ≤ c ∧ c ≤ 90) || (decide (97 ≤ c ∧ c ≤ 122) || decide (c = 95)))
def dotNum (c : Nat) : Bool := digitC c || decide (c = 46)
def rest (p u : T) : Option T := if u.take p.length = p then some (u.drop p.length) else none
theorem rest_iff {p u r : T} : u = p ++ r ↔ rest p u = some r := by
  unfold rest
  constructor
  · rintro rfl; simp
  · intro h; split at h
    · rename_i k; cases h; have := List.take_append_drop p.length u; rw [k] at this; exact this.symm
    · cases h
def Alt {α β : Type} (P Q : α → β → Prop) (u : α) (b : β) : Prop := P u b ∨ ((∀ b, ¬P u b) ∧ Q u b)
theorem alt_iff {α β : Type} {P Q : α → β → Prop} {f g : α → Option β} (h : ∀ u b, P u b ↔ f u = some b) (h' : ∀ u b, Q u b ↔ g u = some b) (u b) : Alt P Q u b ↔ (f u).or (g u) = some b := by
  unfold Alt; simp only [h, h']; cases f u <;> simp
/-- p and then the longest run of digits and dots, which is not empty -/
def numbered (p : T) (mk : T → Hit) (u : T) : Option (Hit × T) := (rest p u).bind fun r => if r.takeWhile dotNum = [] then none else some (mk (r.takeWhile dotNum), r.dropWhile dotNum)
def Numbered (p : T) (mk : T → Hit) (u : T) (b : Hit × T) : Prop := ∃ v r, u = p ++ (v ++ r) ∧ v ≠ [] ∧ (∀ c ∈ v, dotNum c = true) ∧ Xs.Stops dotNum r ∧ b = (mk v, r)
theorem numbered_iff {p mk} (u b) : Numbered p mk u b ↔ numbered p mk u = some b := by
  unfold numbered
  constructor
  · rintro ⟨v, r, e, h0, h1, h2, rfl⟩
    rw [rest_iff.1 e, Option.bind_some, (run_split dotNum h1 h2).1, (run_split dotNum h1 h2).2, if_neg h0]
  · intro h
    obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, r', rfl, h1, h2⟩ := run_has dotNum r
    rw [(run_split dotNum h1 h2).1, (run_split dotNum h1 h2).2] at h
    split at h
    · cases h
    · rename_i h0; cases h; exact ⟨v, r', rest_iff.2 e, h0, h1, h2, rfl⟩
/-- `(?:\.(\d[0-9.]*))?` -/
def vers (q : T) : Option T × T := match q with
  | 46 :: c :: r => if digitC c = true then (some (c :: r.takeWhile dotNum), r.dropWhile dotNum) else (none, q)
  | q => (none, q)
def Vers (q : T) (b : Option T × T) : Prop := (∃ c v r, q = 46 :: c :: (v ++ r) ∧ digitC c = true ∧ (∀ d ∈ v, dotNum d = true) ∧ Xs.Stops dotNum r ∧ b = (some (c :: v), r)) ∨ ((∀ c r, q = 46 :: c :: r → ¬digitC c = true) ∧ b = (none, q))
theorem vers_iff {q b} : Vers q b ↔ b = vers q := by
  unfold vers Vers; split
  · rename_i c r
    obtain ⟨v, r', rfl, h1, h2⟩ := run_has dotNum r
    rw [(run_split dotNum h1 h2).1, (run_split dotNum h1 h2).2]
    by_cases h : digitC c = true
    · rw [if_pos h]
      constructor
      · rintro (⟨c', v', r'', e, _, h1', h2', rfl⟩ | ⟨n, _⟩)
        · simp only [List.cons.injEq, true_and] at e; obtain ⟨rfl, e⟩ := e
          have a := run_split dotNum h1' h2'; rw [← e, (run_split dotNum h1 h2).1, (run_split dotNum h1 h2).2] at a
          rw [a.1, a.2]
        · exact absurd h (n _ _ rfl)
      · rintro rfl; exact .inl ⟨c, v, r', rfl, h, h1, h2, rfl⟩
    · rw [if_neg h]
      constructor
      · rintro (⟨c', v', r'', e, h', _⟩ | ⟨_, e⟩)
        · simp only [List.cons.injEq, true_and] at e; obtain ⟨rfl, _⟩ := e; exact absurd h' h
        · exact e
      · rintro rfl; exact .inr ⟨fun _ _ e => (by cases e; exact h), rfl⟩
  · rename_i n
    constructor
    · rintro (⟨c', v', r'', e, _⟩ | ⟨_, e⟩)
      · exact absurd e (n _ _)
      · exact e
    · rintro rfl; exact .inr ⟨fun _ _ e => absurd e (n _ _), rfl⟩
/-- `(_\w+)?\.so` -/
def thr (r : T) : Option (Option T × T) := match r with
  | 95 :: r => if r.takeWhile wordB = [] then none else (rest (cs ".so") (r.dropWhile wordB)).map fun q => (some (95 :: r.takeWhile wordB), q)
  | r => (rest (cs ".so") r).map fun q => (none, q)
def Thr (r : T) (b : Option T × T) : Prop := (∃ t q, r = 95 :: (t ++ (cs ".so" ++ q)) ∧ t ≠ [] ∧ (∀ c ∈ t, wordB c = true) ∧ b = (some (95 :: t), q)) ∨ ∃ q, r = cs ".so" ++ q ∧ b = (none, q)
theorem thr_iff {r b} : Thr r b ↔ thr r = some b := by
  unfold thr; split
  · rename_i r
    constructor
    · rintro (⟨t, q, e, h0, h1, rfl⟩ | ⟨q, e, _⟩)
      · cases e
        have s := run_split wordB (b := cs ".so" ++ q) h1 (fun d e => by cases e; decide)
        rw [s.1, s.2, if_neg h0, rest_iff.1 rfl]; rfl
      · cases e
    · intro h; split at h
      · cases h
      · rename_i h0
        obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨t, r', rfl, h1, h2⟩ := run_has wordB r
        rw [(run_split wordB h1 h2).1] at h0 ⊢; rw [(run_split wordB h1 h2).2] at e
        exact .inl ⟨t, q, by rw [← rest_iff.2 e], h0, h1, rfl⟩
  · rename_i n
    constructor
    · rintro (⟨t, q, e, _⟩ | ⟨q, e, rfl⟩)
      · exact absurd e (n _)
      · rw [rest_iff.1 e]; rfl
    · intro h; obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inr ⟨q, rest_iff.2 e, rfl⟩
def soHit (u : T) : Option (Hit × T) := (rest (cs "libc") u).bind fun r => (thr r).map fun x => (.so x.1 (vers x.2).1, (vers x.2).2)
def SoHit (u : T) (b : Hit × T) : Prop := ∃ r t q v r', u = cs "libc" ++ r ∧ Thr r (t, q) ∧ Vers q (v, r') ∧ b = (.so t v, r')
theorem soHit_iff (u b) : SoHit u b ↔ soHit u = some b := by
  unfold soHit
  constructor
  · rintro ⟨r, t, q, v, r', e, h, k, rfl⟩
    rw [rest_iff.1 e, Option.bind_some, thr_iff.1 h, Option.map_some, ← vers_iff.1 k]
  · intro h
    obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨t, q⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r, t, q, _, _, rest_iff.2 e, thr_iff.2 h', vers_iff.2 rfl, rfl⟩
/-- `.so`, where the dot is any byte but a newline -/
def soAny (r : T) : Option T := match r with | c :: 115 :: 111 :: q => if c = 10 then none else some q | _ => none
def SoAny (r q : T) : Prop := ∃ c, r = c :: 115 :: 111 :: q ∧ c ≠ 10
theorem soAny_iff (r q) : SoAny r q ↔ soAny r = some q := by
  unfold soAny; split
  · rename_i c q'
    by_cases h : c = 10
    · rw [if_pos h]; exact ⟨fun ⟨_, e, n⟩ => (by cases e; exact absurd h n), fun e => by cases e⟩
    · rw [if_neg h]; exact ⟨fun ⟨_, e, _⟩ => (by cases e; rfl), fun e => (by cases e; exact ⟨c, rfl, h⟩)⟩
  · rename_i n; exact ⟨fun ⟨_, e, _⟩ => absurd e (n _ _), fun e => by cases e⟩
/-- The k characters at the start of r are word characters. -/
def Lead (r : T) (k : Nat) : Prop := k ≤ r.length ∧ ∀ c ∈ r.take k, wordB c = true
theorem lead_iff : ∀ {r : T} {k}, Lead r k ↔ k ≤ (r.takeWhile wordB).length
  | r, 0 => by simp [Lead]
  | [], k + 1 => by simp [Lead]
  | c :: r, k + 1 => by
    have := lead_iff (r := r) (k := k)
    unfold Lead at this ⊢
    by_cases h : wordB c = true
    · simp only [List.length_cons, List.take_succ_cons, List.mem_cons, forall_eq_or_imp, h, true_and, List.takeWhile_cons, if_true, Nat.succ_le_succ_iff]; exact this
    · simp [h]
/-- The longest of at most n characters behind which `.so` stands -/
def back : Nat → T → Option T
  | 0, _ => none
  | n + 1, r => (soAny (r.drop (n + 1))).or (back n r)
theorem back_iff {r q : T} : ∀ {n}, back n r = some q ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ soAny (r.drop k) = some q ∧ ∀ j, k < j → j ≤ n → soAny (r.drop j) = none
  | 0 => ⟨fun h => (by cases h), fun ⟨k, a, b, _⟩ => by omega⟩
  | n + 1 => by
    unfold back
    cases h : soAny (r.drop (n + 1)) with
    | some x =>
      rw [Option.some_or]
      constructor
      · intro e; cases e; exact ⟨n + 1, by omega, by omega, h, fun j a b => by omega⟩
      · rintro ⟨k, a, b, c, d⟩
        by_cases z : k = n + 1
        · subst z; rw [h] at c; exact c
        · rw [d (n + 1) (by omega) (by omega)] at h; cases h
    | none =>
      rw [Option.none_or, back_iff]
      constructor
      · rintro ⟨k, a, b, c, d⟩
        exact ⟨k, a, by omega, c, fun j e f => if z : j = n + 1 then (by subst z; exact h) else d j e (by omega)⟩
      · rintro ⟨k, a, b, c, d⟩
        have : k ≠ n + 1 := by rintro rfl; rw [h] at c; cases c
        exact ⟨k, a, by omega, c, fun j e f => d j e (by omega)⟩
/-- `(?:-\w+)?.so`: as many word characters as leave `.so` behind them -/
def dashed (r : T) : Option T := match r with | 45 :: r => back (r.takeWhile wordB).length r | _ => none
def Dashed (r q : T) : Prop := ∃ r' k, r = 45 :: r' ∧ 1 ≤ k ∧ Lead r' k ∧ SoAny (r'.drop k) q ∧ ∀ j, k < j → Lead r' j → ∀ q', ¬SoAny (r'.drop j) q'
theorem dashed_iff (r q) : Dashed r q ↔ dashed r = some q := by
  unfold dashed; split
  · rename_i r
    rw [back_iff]
    constructor
    · rintro ⟨r', k, e, a, b, c, d⟩
      cases e
      exact ⟨k, a, lead_iff.1 b, (soAny_iff _ _).1 c, fun j e f => Option.eq_none_iff_forall_ne_some.2 fun q' z => d j e (lead_iff.2 f) q' ((soAny_iff _ _).2 z)⟩
    · rintro ⟨k, a, b, c, d⟩
      exact ⟨r, k, rfl, a, lead_iff.2 b, (soAny_iff _ _).2 c, fun j e f q' z => by have := (soAny_iff _ _).1 z; rw [d j e (lead_iff.1 f)] at this; cases this⟩
  · rename_i n; exact ⟨fun ⟨_, _, e, _⟩ => absurd e (n _), fun e => by cases e⟩
def muslHit (u : T) : Option (Hit × T) := ((rest (cs "libc.musl") u).or (rest (cs "ld-musl") u)).bind fun r => ((dashed r).or (soAny r)).map fun q => (.muslSo (vers q).1, (vers q).2)
def MuslHit (u : T) (b : Hit × T) : Prop := ∃ r q v r', (u = cs "libc.musl" ++ r ∨ u = cs "ld-musl" ++ r) ∧ Alt Dashed SoAny r q ∧ Vers q (v, r') ∧ b = (.muslSo v, r')
theorem muslHit_iff (u b) : MuslHit u b ↔ muslHit u = some b := by
  have two : ∀ r, (u = cs "libc.musl" ++ r ∨ u = cs "ld-musl" ++ r) ↔ (rest (cs "libc.musl") u).or (rest (cs "ld-musl") u) = some r := by
    intro r
    rw [Option.or_eq_some_iff, ← rest_iff, ← rest_iff]
    constructor
    · rintro (h | h)
      · exact .inl h
      · refine .inr ⟨?_, h⟩
        subst h; rfl
    · rintro (h | ⟨_, h⟩)
      · exact .inl h
      · exact .inr h
  unfold muslHit
  constructor
  · rintro ⟨r, q, v, r', e, h, k, rfl⟩
    rw [(two r).1 e, Option.bind_some, (alt_iff dashed_iff soAny_iff _ _).1 h, Option.map_some, ← vers_iff.1 k]
  · intro h
    obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r, q, _, _, (two r).2 e, (alt_iff dashed_iff soAny_iff _ _).2 h', vers_iff.2 rfl, rfl⟩
def initHit (u : T) : Option (Hit × T) := (rest (cs "__libc_init") u).map fun r => (.init, r)
def InitHit (u : T) (b : Hit × T) : Prop := ∃ r, u = cs "__libc_init" ++ r ∧ b = (.init, r)
theorem initHit_iff (u b) : InitHit u b ↔ initHit u = some b := by
  unfold initHit InitHit; rw [Option.map_eq_some_iff]; simp only [rest_iff]; exact ⟨fun ⟨r, a, b⟩ => ⟨r, a, b.symm⟩, fun ⟨r, a, b⟩ => ⟨r, a, b.symm⟩⟩
def hitAt (u : T) : Option (Hit × T) := (initHit u).or ((numbered (cs "GLIBC_") .glibc u).or ((soHit u).or ((numbered (cs "musl-") .musl u).or (muslHit u))))
/-- The alternatives of libc_search at the start of u, the first that is there -/
def IsHit : T → Hit × T → Prop := Alt InitHit (Alt (Numbered (cs "GLIBC_") .glibc) (Alt SoHit (Alt (Numbered (cs "musl-") .musl) MuslHit)))
theorem isHit_iff (u b) : IsHit u b ↔ hitAt u = some b := alt_iff initHit_iff (alt_iff numbered_iff (alt_iff soHit_iff (alt_iff numbered_iff muslHit_iff))) u b
/-- One of the three words is in the bytes. -/
def Marked (b : T) : Prop := cs "libc" <:+: b ∨ cs "GLIBC" <:+: b ∨ cs "musl" <:+: b
instance {b} : Decidable (Marked b) := by unfold Marked; infer_instance
def spotted (b : T) (pos : Nat) : Option (Hit × T) := if Marked b then firstAt hitAt (b.drop pos) else none
/-- The first place from pos on where an alternative is, when one of the words is anywhere in b -/
def Look (b : T) (pos : Nat) (m : Option (Hit × T)) : Prop := (∀ x, Marked b → First IsHit (b.drop pos) x → m = some x) ∧ ((Marked b → ∀ x, ¬First IsHit (b.drop pos) x) → m = none)
theorem spotted_iff {b pos m} : Look b pos m ↔ m = spotted b pos := by
  unfold Look spotted
  simp only [first_iff isHit_iff]
  by_cases h : Marked b
  · rw [if_pos h]
    cases k : firstAt hitAt (b.drop pos) with
    | none => exact ⟨fun q => q.2 (fun _ _ e => by cases e), fun q => ⟨fun _ _ e => (by cases e), fun _ => q⟩⟩
    | some x => exact ⟨fun q => q.1 x h rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun n => absurd rfl (n h x)⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 (fun a => absurd a h), fun q => ⟨fun _ a => absurd a h, fun _ => q⟩⟩

/-! ### What a match changes (:230-253) -/
abbrev LV := V × Option T
def noVer : X := typeX (cs "expected string or bytes-like object, got 'NoneType'")
def noSub : X := typeX (cs "'NoneType' object is not subscriptable")
/-- `not ver or V(v) > V(ver)` -/
def newer (v : T) (ver : Option T) : Bool := match ver with | none => true | some u => decide (u = []) || later (comps v) (comps u)
def Newer (v : T) (ver : Option T) : Prop := ver = none ∨ ver = some [] ∨ ∃ u, ver = some u ∧ Higher v u
theorem newer_iff {v ver} : Newer v ver ↔ newer v ver = true := by
  unfold Newer newer; cases ver with
  | none => simp
  | some u => simp [higher_iff]
def takes (sv ver : Option T) : Option T := match sv with | some x => if newer x ver = true then sv else ver | none => ver
def Takes (sv ver z : Option T) : Prop := ((∃ x, sv = some x ∧ Newer x ver) → z = sv) ∧ (¬(∃ x, sv = some x ∧ Newer x ver) → z = ver)
theorem takes_iff {sv ver z} : Takes sv ver z ↔ z = takes sv ver := by
  unfold Takes takes; cases sv with
  | none => simp
  | some x =>
    simp only [Option.some.injEq, exists_eq_left', newer_iff]
    by_cases h : newer x ver = true <;> simp [h]
def stepM (h : Hit) (lib : V) (ver : Option T) : M LV := fun w s => (match h with
  | .init => ifV lib (return (lib, ver)) (return (st "libc", ver))
  | .glibc v => if keyText s lib = st "glibc" then (match ver with | none => raise noVer | some u => if later (comps v) (comps u) = true then return (lib, some v) else return (lib, ver)) else return (st "glibc", some v)
  | .so t sv => if keyText s lib = st "glibc" ∨ keyText s lib = st "musl" then return (lib, ver) else match t with
    | none => return (st "libc", takes sv ver)
    | some t => match takes sv ver with | none => raise noSub | some u => if t <:+ u then return (st "libc", some u) else return (st "libc", some (u ++ t))
  | .musl v => return (st "musl", takes (some v) ver)
  | .muslSo sv => return (st "musl", takes sv ver) : M LV) w s
/-- An instance of a subclass of str is compared by its text. For glibc the version of lib is compared without a spotted at None, and the name of the threads is taken from the end of a version that may be None. -/
def StepAt (h : Hit) (lib : V) (ver : Option T) (w : World) (s : S) (y : R LV) : Prop :=
  (h = .init → IfV lib w s y (fun s => y = (.ok (lib, ver), s)) fun s => y = (.ok (st "libc", ver), s)) ∧
  (∀ v, h = .glibc v → (¬keyText s lib = st "glibc" → y = (.ok (st "glibc", some v), s)) ∧ (keyText s lib = st "glibc" → (ver = none → y = (.error noVer, s)) ∧ ∀ u, ver = some u → (Higher v u → y = (.ok (lib, some v), s)) ∧ (¬Higher v u → y = (.ok (lib, ver), s)))) ∧
  (∀ t sv, h = .so t sv → (keyText s lib = st "glibc" ∨ keyText s lib = st "musl" → y = (.ok (lib, ver), s)) ∧ (¬(keyText s lib = st "glibc" ∨ keyText s lib = st "musl") → ∀ z, Takes sv ver z → (t = none → y = (.ok (st "libc", z), s)) ∧
    ∀ t', t = some t' → (z = none → y = (.error noSub, s)) ∧ ∀ u, z = some u → ((∃ a, a ++ t' = u) → y = (.ok (st "libc", some u), s)) ∧ (¬(∃ a, a ++ t' = u) → y = (.ok (st "libc", some (u ++ t')), s)))) ∧
  (∀ v, h = .musl v → ∀ z, Takes (some v) ver z → y = (.ok (st "musl", z), s)) ∧ (∀ sv, h = .muslSo sv → ∀ z, Takes sv ver z → y = (.ok (st "musl", z), s))
theorem step_iff {h lib ver w s y} : StepAt h lib ver w s y ↔ y = stepM h lib ver w s := by
  unfold StepAt stepM
  simp only [takes_iff, higher_iff]
  cases h with
  | init => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_implies]; exact ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
  | glibc v =>
    simp only [reduceCtorEq, false_implies, implies_true, and_true, true_and, Hit.glibc.injEq, forall_eq']
    by_cases k : keyText s lib = st "glibc"
    · simp only [k, not_true, false_implies, true_and, true_implies, if_true]
      cases ver with
      | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, and_true]; exact Iff.rfl
      | some u => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', ite_run]; exact if_iff Iff.rfl Iff.rfl
    · simp only [k, not_false_iff, true_implies, false_implies, and_true, if_false]; exact Iff.rfl
  | so t sv =>
    simp only [reduceCtorEq, false_implies, implies_true, and_true, true_and, Hit.so.injEq, and_imp, forall_eq_apply_imp_iff, forall_eq', forall_eq]
    refine Iff.trans ⟨fun q => q t sv rfl rfl, fun q _ _ e e' => by subst e; subst e'; exact q⟩ ?_
    by_cases k : keyText s lib = st "glibc" ∨ keyText s lib = st "musl"
    · rw [if_pos k]; exact ⟨fun q => q.1 k, fun q => ⟨fun _ => q, fun n => absurd k n⟩⟩
    rw [if_neg k]; refine Iff.trans ⟨fun q => q.2 k, fun q => ⟨fun a => absurd a k, fun _ => q⟩⟩ ?_
    cases t with
    | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, and_true]; exact Iff.rfl
    | some t =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      cases takes sv ver with
      | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, and_true]; exact Iff.rfl
      | some u => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', ite_run]; exact if_iff (c := t <:+ u) Iff.rfl Iff.rfl
  | musl v => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_and, Hit.musl.injEq, forall_eq', forall_eq]; exact Iff.rfl
  | muslSo sv => simp only [reduceCtorEq, false_implies, implies_true, true_and, Hit.muslSo.injEq, forall_eq', forall_eq]; exact Iff.rfl

/-! ### The chunks (:209-253) -/
/-- `f.read(chunksize)`: bytes -/
def readB (f size : V) : M T := do let c ← method "read" f [size]; onSome (rawOf c) (fun t => return t) (raise badShape)
def ReadB (f size : V) (w : World) (s : S) (y : R T) : Prop := Got (Method "read" f [size] [] w s) y fun c s => OnSome (rawOf c) (fun t => y = (.ok t, s)) (y = (.error badShape, s))
theorem readB_iff {f z w s y} : ReadB f z w s y ↔ y = readB f z w s := by unfold readB; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
instance {m : Option (Hit × T)} : Decidable (∃ h, m = some (h, [])) := match m with
  | none => .isFalse fun ⟨_, e⟩ => by cases e
  | some (h, []) => .isTrue ⟨h, rfl⟩
  | some (_, _ :: _) => .isFalse fun ⟨_, e⟩ => by cases e
def scan (f size : V) : Nat → T → Nat → V → Option T → M LV
  | 0, _, _, _, _ => raise fuelX
  | n + 1, b, pos, lib, ver => if pos < b.length then
      let m := spotted b pos
      let go : M LV := onSome m (fun x => do let z ← stepM x.1 lib ver; scan f size n b (b.length - x.2.length) z.1 z.2) (return (lib, ver))
      if m = none ∨ ∃ h, m = some (h, []) then do
        let c ← readB f size
        if c = [] then go else scan f size n (b.drop (max pos (b.length - 1000)) ++ c) 0 lib ver
      else go
    else return (lib, ver)
/-- A match that ends with what was read, or none, asks for one more chunk: when there is one, it goes on with the last 1000 bytes, or fewer when pos is behind their start, and this chunk. -/
def Scan (f size : V) (w : World) (y : R LV) : Nat → T → Nat → V → Option T → S → Prop
  | 0, _, _, _, _, s => y = (.error fuelX, s)
  | n + 1, b, pos, lib, ver, s => (pos < b.length → ∀ m, Look b pos m →
      let Go (s : S) : Prop := OnSome m (fun x => Got (StepAt x.1 lib ver w s) y fun z s => Scan f size w y n b (b.length - x.2.length) z.1 z.2 s) (y = (.ok (lib, ver), s))
      ((m = none ∨ ∃ h, m = some (h, [])) → Got (ReadB f size w s) y fun c s => (c = [] → Go s) ∧ (¬c = [] → Scan f size w y n (b.drop (max pos (b.length - 1000)) ++ c) 0 lib ver s)) ∧ (¬(m = none ∨ ∃ h, m = some (h, [])) → Go s)) ∧
      (¬pos < b.length → y = (.ok (lib, ver), s))
theorem scan_iff {f z w y} : ∀ n b pos lib ver s, Scan f z w y n b pos lib ver s ↔ y = scan f z n b pos lib ver w s
  | 0, _, _, _, _, _ => Iff.rfl
  | n + 1, b, pos, lib, ver, s => by
    unfold Scan scan
    have go : ∀ s, OnSome (spotted b pos) (fun x => Got (StepAt x.1 lib ver w s) y fun z' s => Scan f z w y n b (b.length - x.2.length) z'.1 z'.2 s) (y = (.ok (lib, ver), s)) ↔
        y = (onSome (spotted b pos) (fun x => do let z' ← stepM x.1 lib ver; scan f z n b (b.length - x.2.length) z'.1 z'.2) (return (lib, ver)) : M LV) w s :=
      fun s => onSome_iff (fun x => by rw [bind_run]; exact got_iff (fun _ => step_iff) fun _ _ => scan_iff n _ _ _ _ _) Iff.rfl
    rw [ite_run]
    refine if_iff ?_ Iff.rfl
    simp only [spotted_iff, forall_eq]
    rw [ite_run]
    exact if_iff (by rw [bind_run]; exact got_iff (fun _ => readB_iff) fun _ _ => by rw [ite_run]; exact if_iff (go _) (scan_iff n _ _ _ _ _)) (go s)
theorem scan_le {f z} : ∀ n b pos lib ver, Le (scan f z n b pos lib ver) (scan f z (n + 1) b pos lib ver)
  | 0, _, _, _, _ => le_none _
  | n + 1, b, pos, lib, ver => by
    rw [scan, scan.eq_2 f z b pos lib ver (n + 1)]
    have go : Le (onSome (spotted b pos) (fun x => do let z' ← stepM x.1 lib ver; scan f z n b (b.length - x.2.length) z'.1 z'.2) (return (lib, ver)) : M LV)
        (onSome (spotted b pos) (fun x => do let z' ← stepM x.1 lib ver; scan f z (n + 1) b (b.length - x.2.length) z'.1 z'.2) (return (lib, ver))) := le_onSome (fun _ => le_bind (le_refl _) fun _ => scan_le n _ _ _ _) (le_refl _)
    exact le_ite (le_ite (le_bind (le_refl _) fun _ => le_ite go (scan_le n _ _ _ _)) go) (le_refl _)

/-! ### libc_ver (:158-254) -/
/-- A global, or an attribute of a module, that is there -/
def glob (n : String) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (.error badShape, s)
def Glob {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := OnSome (s.attrs (cs n)) K (y = (.error badShape, s))
theorem glob_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Glob s n y K ↔ y = Then (glob n w s) k := by
  refine (optR_iff (p := fun v => k v s) (q := (.error badShape, s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold glob; cases s.attrs (cs n) <;> rfl
def intsOf (v : V) : Option (List Int) := (Dt.tupleOf v).bind fun l => l.mapM fun | .int i => some i | _ => none
/-- `t.split(maxsplit=1)`, when it has two parts: the first word, and all from the second one on -/
def two (t : T) : Option (T × T) := let u := t.dropWhile blankT
  let r := (u.dropWhile (!blankT ·)).dropWhile blankT
  if u.takeWhile (!blankT ·) = [] ∨ r = [] then none else some (u.takeWhile (!blankT ·), r)
def Two (t : T) (x : T × T) : Prop := ∃ a b, t = a ++ (x.1 ++ (b ++ x.2)) ∧ (∀ c ∈ a, blankT c = true) ∧ x.1 ≠ [] ∧ (∀ c ∈ x.1, blankT c = false) ∧ b ≠ [] ∧ (∀ c ∈ b, blankT c = true) ∧ x.2 ≠ [] ∧ Xs.Stops blankT x.2
theorem two_iff {t x} : Two t x ↔ two t = some x := by
  unfold two; dsimp only
  constructor
  · rintro ⟨a, b, rfl, ha, h0, h1, b0, hb, r0, hr⟩
    obtain ⟨u, r⟩ := x; dsimp only at *
    obtain ⟨c, u', rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨d, b', rfl⟩ := List.exists_cons_of_ne_nil b0
    rw [(run_split blankT ha (fun e h => by cases h; exact h1 _ (by simp))).2]
    have s := run_split (!blankT ·) (a := c :: u') (b := d :: b' ++ r) (fun e h => by simp [h1 e h]) (fun e h => by cases h; simp [hb d (by simp)])
    rw [s.1, s.2, (run_split blankT hb hr).2, if_neg (by simp [r0])]
  · intro h
    obtain ⟨a, m, rfl, ha, hm⟩ := run_has blankT t
    rw [(run_split blankT ha hm).2] at h
    obtain ⟨u, m', rfl, hu, hm'⟩ := run_has (!blankT ·) m
    rw [(run_split (!blankT ·) hu hm').1, (run_split (!blankT ·) hu hm').2] at h
    obtain ⟨b, r, rfl, hb, hr⟩ := run_has blankT m'
    rw [(run_split blankT hb hr).2] at h
    split at h
    · cases h
    · rename_i n; cases h
      have n := not_or.1 n
      refine ⟨a, b, rfl, ha, n.1, fun c hc => by simpa using hu c hc, ?_, hb, n.2, hr⟩
      rintro rfl
      obtain ⟨c, r', rfl⟩ := List.exists_cons_of_ne_nil n.2
      have h1 := hm' c rfl; have h2 := hr c rfl; simp [h2] at h1
/-- `os.confstr('CS_GNU_LIBC_VERSION')` in its try, as two parts. None and a number have no split, which is an AttributeError that the function takes. -/
def confstr : M (Option (T × T)) := tryX (do
  let v ← call "os.confstr" [st "CS_GNU_LIBC_VERSION"]
  onSome (textOf v) (fun t => return two t) (if known v = true ∧ rawOf v = none then return none else raise badShape)) ["AttributeError", "ValueError", "OSError"] fun _ => return none
def Confstr (w : World) (s : S) (y : R (Option (T × T))) : Prop := Tried (fun z => On (w.ask "os.confstr" [st "CS_GNU_LIBC_VERSION"] s) z fun v s => OnSome (textOf v) (fun t => ∀ p, (∀ x, p = some x ↔ Two t x) → z = (.ok p, s))
  ((known v = true ∧ rawOf v = none → z = (.ok none, s)) ∧ (¬(known v = true ∧ rawOf v = none) → z = (.error badShape, s)))) ["AttributeError", "ValueError", "OSError"] y (fun _ s => y = (.ok none, s)) fun p s => y = (.ok p, s)
theorem two_unique {t p} : (∀ x, p = some x ↔ Two t x) ↔ p = two t := by
  simp only [two_iff]; exact ⟨fun h => Option.ext fun x => h x, fun h x => by rw [h]⟩
theorem confstr_iff {w s y} : Confstr w s y ↔ y = confstr w s := by
  unfold confstr; rw [try_run]
  exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => onSome_iff (fun _ => by simp only [two_unique, forall_eq]; exact Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- From `os.path.realpath(executable)` on (:205-254). The file is closed by the with statement in every case. -/
def scanFile (n : Nat) (exe lib version size : V) : M V := do
  let e ← call "os.path.realpath" [exe]
  let f ← call "open" [e, st "rb"]
  let z ← withM (raise badShape) f fun g => do let b ← readB g size; scan g size n b 0 lib none
  return Dt.tupleV [z.1, match z.2 with | none => version | some v => .str v]
def ScanFile (n : Nat) (exe lib version size : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.realpath" [exe] s) y fun e s => On (w.ask "open" [e, st "rb"] s) y fun f s =>
  Got (WithM (fun s x => x = (.error badShape, s)) f (fun g s x => Got (ReadB g size w s) x fun b s => Scan g size w x n b 0 lib none s) w s) y fun z s =>
  (z.2 = none → y = (.ok (Dt.tupleV [z.1, version]), s)) ∧ ∀ v, z.2 = some v → y = (.ok (Dt.tupleV [z.1, .str v]), s)
theorem scanFile_iff {n e l v z w s y} : ScanFile n e l v z w s y ↔ y = scanFile n e l v z w s := by
  unfold scanFile; simp only [bind_run]
  refine on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by rw [bind_run]; exact got_iff (fun _ => readB_iff) fun _ _ => scan_iff _ _ _ _ _ _) fun a _ => ?_
  obtain ⟨l', r⟩ := a
  cases r with
  | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
  | some r => exact ⟨fun q => q.2 r rfl, fun q => ⟨fun e => (by cases e), fun _ e => (by cases e; exact q)⟩⟩
def libcVer (n : Nat) (exe lib version size : V) : M V := ifV exe (scanFile n exe lib version size) do
  let p ← glob "sys.platform"
  if p = st "emscripten" then do
    let v ← glob "sys._emscripten_info.emscripten_version"
    onSome (intsOf v) (fun l => return Dt.tupleV [st "emscripten", .str (Im.joined (cs ".") (l.map Bd.num))]) (raise badShape)
  else do
    let c ← confstr
    onSome c (fun x => return Dt.tupleV [.str x.1, .str x.2]) do
      let e ← glob "sys.executable"
      ifV e (scanFile n e lib version size) (return Dt.tupleV [lib, version])
def LibcVerAt (n : Nat) (exe lib version size : V) (w : World) (s : S) (y : R V) : Prop := IfV exe w s y (ScanFile n exe lib version size w · y) fun s => Glob s "sys.platform" y fun p =>
  (p = st "emscripten" → Glob s "sys._emscripten_info.emscripten_version" y fun v => OnSome (intsOf v) (fun l => y = (.ok (Dt.tupleV [st "emscripten", .str (Im.joined (cs ".") (l.map Bd.num))]), s)) (y = (.error badShape, s))) ∧
  (¬p = st "emscripten" → Got (Confstr w s) y fun c s => OnSome c (fun x => y = (.ok (Dt.tupleV [.str x.1, .str x.2]), s)) (Glob s "sys.executable" y fun e => IfV e w s y (ScanFile n e lib version size w · y) fun s => y = (.ok (Dt.tupleV [lib, version]), s)))
theorem libcVer_iff {n e l v z w s y} : LibcVerAt n e l v z w s y ↔ y = libcVer n e l v z w s := by
  unfold libcVer
  exact ifV_iff (fun _ => scanFile_iff) fun _ => by
    rw [bind_run]; exact glob_iff fun _ => by
      rw [ite_run]; exact if_iff (by rw [bind_run]; exact glob_iff fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (by
        rw [bind_run]; exact got_iff (fun _ => confstr_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) (by rw [bind_run]; exact glob_iff fun _ => ifV_iff (fun _ => scanFile_iff) fun _ => Iff.rfl))
theorem scanFile_le {n e l v z} : Le (scanFile n e l v z) (scanFile (n + 1) e l v z) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (withM_le fun _ => le_bind (le_refl _) fun _ => scan_le n _ _ _ _) fun _ => le_refl _
theorem libcVer_settled (e l v z : V) : Settled fun n => libcVer n e l v z := settled fun _ => le_ifV scanFile_le (le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_onSome (fun _ => le_refl _) (le_bind (le_refl _) fun _ => le_ifV scanFile_le (le_refl _))))
/-- A slice of v, as sliceOf; a dict has no key that is a slice, and the KeyError has the repr of the slice. -/
def sliceD (v : V) (sign rep : String) (f : {α : Type} → List α → List α) : M V := if (pairsOf v).isSome = true then raise (builtinX "KeyError" ["LookupError"] (cs rep)) else sliceOf v sign f
def SliceD (v : V) (sign rep : String) (f : {α : Type} → List α → List α) (w : World) (s : S) (y : R V) : Prop := ((pairsOf v).isSome = true → y = (.error (builtinX "KeyError" ["LookupError"] (cs rep)), s)) ∧ (¬(pairsOf v).isSome = true → SliceOf v sign f w s y)
theorem sliceD_iff {v sign rep w s y} {f : {α : Type} → List α → List α} : SliceD v sign rep f w s y ↔ y = sliceD v sign rep f w s := by unfold sliceD; rw [ite_run]; exact if_iff Iff.rfl sliceOf_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
