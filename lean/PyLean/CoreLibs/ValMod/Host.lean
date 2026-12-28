import PyLean.CoreLibs.ValMod.Run
import PyLean.CoreLibs.NetMod.CjWords

/-!
Host names, ports and paths of Lib/http/cookiejar.py on actual texts: the bodies of NetMod/CjWords.lean run in the world of values.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

variable {U : Type}

/-! ### IPV4_RE = `\.\d+$` and cut_port_re = `:\d+$`, both re.ASCII -/

/-- A search for `<c>\d+$`: where the match begins, if there is one. `$` is the end or the place before a last line feed. The digits at the end are found from the right. -/
def tailNum (c : Nat) (t : T) : Option Nat :=
  let u := if t.getLast? = some 10 then t.dropLast else t
  let d := (u.reverse.takeWhile digit).length
  if d = 0 then none else if u.reverse[d]? = some c then some (u.length - d - 1) else none
/-- `t` ends with `c` and digits, and at most one line feed after them -/
def EndsNum (c : Nat) (t : T) : Prop := ∃ a d e, t = a ++ c :: (d ++ e) ∧ d ≠ [] ∧ (∀ x ∈ d, digit x = true) ∧ (e = [] ∨ e = [10])

theorem takeWhile_all {p : Nat → Bool} {l r : List Nat} (h : ∀ x ∈ l, p x = true) (h' : ∀ x, r.head? = some x → p x = false) : (l ++ r).takeWhile p = l := by
  induction l with
  | nil => cases r with
    | nil => rfl
    | cons x r => simp [h' x rfl]
  | cons x l ih => simp [h x (by simp), ih fun y hy => h y (by simp [hy])]
theorem dropWhile_all {p : Nat → Bool} {l r : List Nat} (h : ∀ x ∈ l, p x = true) (h' : ∀ x, r.head? = some x → p x = false) : (l ++ r).dropWhile p = r := by
  induction l with
  | nil => cases r with
    | nil => rfl
    | cons x r => simp [h' x rfl]
  | cons x l ih => simp [h x (by simp), ih fun y hy => h y (by simp [hy])]
theorem mem_takeWhile {p : Nat → Bool} {l : List Nat} : ∀ x ∈ l.takeWhile p, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx; rw [List.takeWhile_cons] at hx; split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · assumption
      · exact ih x hx
    · simp at hx

theorem tailNum_core {c : Nat} (hc : digit c = false) (u : T) (i : Nat) :
    ((if (u.reverse.takeWhile digit).length = 0 then none else if u.reverse[(u.reverse.takeWhile digit).length]? = some c then some (u.length - (u.reverse.takeWhile digit).length - 1) else none) = some i) ↔
    ∃ a d, u = a ++ c :: d ∧ a.length = i ∧ d ≠ [] ∧ ∀ x ∈ d, digit x = true := by
  generalize hv : u.reverse = v
  have hu : u = v.reverse := by rw [← hv]; simp
  subst hu
  constructor
  · intro h
    split at h
    · cases h
    · rename_i h0
      split at h
      · rename_i h1
        refine ⟨(v.drop ((v.takeWhile digit).length + 1)).reverse, (v.takeWhile digit).reverse, ?_, ?_, ?_, ?_⟩
        · have h2 : v = v.takeWhile digit ++ c :: v.drop ((v.takeWhile digit).length + 1) := by
            obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h1
            conv => lhs; rw [← List.take_append_drop (v.takeWhile digit).length v]
            rw [List.drop_eq_getElem_cons hlt, he]
            congr 1
            exact TextLibs.Url.take_takeWhile digit v
          conv => lhs; rw [h2]
          simp
        · injection h with h; rw [← h]; simp; omega
        · intro x; apply h0; simpa using congrArg List.length x
        · intro x hx; exact mem_takeWhile x (by simpa using hx)
      · cases h
  · rintro ⟨a, d, e, hl, hd, ha⟩
    have hv : v = d.reverse ++ c :: a.reverse := by have := congrArg List.reverse e; simpa using this
    have ht : v.takeWhile digit = d.reverse := by rw [hv]; exact takeWhile_all (by simpa using ha) (by simp [hc])
    rw [ht, hv]
    have : d.length ≠ 0 := by simpa using hd
    simp [this, hl]; omega
theorem tailNum_iff {c : Nat} (hc : digit c = false) (t : T) (i : Nat) :
    tailNum c t = some i ↔ ∃ a d e, t = a ++ c :: (d ++ e) ∧ a.length = i ∧ d ≠ [] ∧ (∀ x ∈ d, digit x = true) ∧ (e = [] ∨ e = [10]) := by
  unfold tailNum
  by_cases h : t.getLast? = some 10
  · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h
    simp only [h, ite_true, List.dropLast_concat]
    rw [tailNum_core hc]
    constructor
    · rintro ⟨a, d, rfl, hl, hd, ha⟩; exact ⟨a, d, [10], by simp, hl, hd, ha, .inr rfl⟩
    · rintro ⟨a, d, e, e1, hl, hd, ha, rfl | rfl⟩
      · exfalso
        rw [List.append_nil] at e1
        have h2 := h; rw [e1] at h2
        have : d.getLast? = some 10 := by
          rw [List.getLast?_append, List.getLast?_cons] at h2
          cases h3 : d.getLast? with
          | none => exact absurd (by simpa using h3) hd
          | some x => rw [h3] at h2; simpa using h2
        exact absurd (ha 10 (List.mem_of_getLast? this)) (by decide)
      · exact ⟨a, d, by have : u ++ [10] = (a ++ c :: d) ++ [10] := by simpa using e1
                        exact List.append_cancel_right this, hl, hd, ha⟩
  · simp only [h, ite_false]
    rw [tailNum_core hc]
    constructor
    · rintro ⟨a, d, rfl, hl, hd, ha⟩; exact ⟨a, d, [], by simp, hl, hd, ha, .inl rfl⟩
    · rintro ⟨a, d, e, rfl, hl, hd, ha, rfl | rfl⟩
      · exact ⟨a, d, by simp, hl, hd, ha⟩
      · exact absurd (by simp [List.getLast?_append, List.getLast?_cons]) h
theorem endsNum_iff {c : Nat} (hc : digit c = false) (t : T) : EndsNum c t ↔ (tailNum c t).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨a, d, e, h1, h2, h3, h4⟩; exact ⟨a.length, (tailNum_iff hc t _).2 ⟨a, d, e, h1, rfl, h2, h3, h4⟩⟩
  · rintro ⟨i, h⟩; obtain ⟨a, d, e, h1, _, h2, h3, h4⟩ := (tailNum_iff hc t i).1 h; exact ⟨a, d, e, h1, h2, h3, h4⟩
instance (t : T) : Decidable (EndsNum 46 t) := decidable_of_iff _ (endsNum_iff (c := 46) (by decide) t).symm
instance (t : T) : Decidable (EndsNum 58 t) := decidable_of_iff _ (endsNum_iff (c := 58) (by decide) t).symm
theorem find_chr (dot : Nat) {s : T} : (dot ∉ s ∧ find s [dot] = -1) ∨ ∃ a b, dot ∉ a ∧ s = a ++ dot :: b ∧ find s [dot] = a.length := by
  by_cases hd : dot ∈ s
  · right
    obtain ⟨a, b, e, ha⟩ := List.eq_append_cons_of_mem hd
    refine ⟨a, b, ha, e, ?_⟩
    unfold find
    have : (List.range (s.length + 1)).find? (At [dot] s) = some a.length := by
      rw [List.find?_range_eq_some]
      refine ⟨(at_iff (by rw [e]; simp)).2 ⟨a, b, rfl, by simp [e]⟩, by rw [e]; simp; omega, ?_⟩
      intro j hj
      have hjl : j ≤ s.length := by rw [e]; simp; omega
      cases h : At [dot] s j with
      | false => rfl
      | true =>
        obtain ⟨n, r, hn, e'⟩ := (at_iff hjl).1 h
        exfalso; apply ha
        have h1 : s[j]? = some dot := by rw [e']; simp [← hn]
        have h2 : s[j]? = a[j]? := by rw [e]; exact List.getElem?_append_left hj
        rw [h2] at h1
        exact List.mem_of_getElem? h1
    rw [this]; rfl
  · left; refine ⟨hd, ?_⟩
    unfold find
    have : (List.range (s.length + 1)).find? (At [dot] s) = none := by
      rw [List.find?_eq_none]; intro i hi h
      obtain ⟨n, r, _, e⟩ := (at_iff (by simp at hi; omega)).1 h
      exact hd (by rw [e]; simp)
    rw [this]; rfl

/-! ### is_HDN, liberal_is_HDN, domain_match, user_domain_match, reach -/

/-- An address: `.` and digits at the end -/
def isIp (t : T) : Bool := decide (EndsNum 46 t)
/-- `cut_port_re.sub("", t, 1)` -/
def cutPort (t : T) : T := match tailNum 58 t with
  | some i => t.take i ++ (if t.getLast? = some 10 then [10] else [])
  | none => t
/-- The two expressions. The value of a match is looked at only for its truth. -/
def hostRe (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "IPV4_RE.search(_)", [.str t] => some (pure (match tailNum 46 t with | some i => .mat t i t.length [] | none => .none))
  | "cut_port_re.sub(_, _, _)", [.str [], .str t, .int 1] => some (pure (.str (cutPort t)))
  | _, _ => none
table hostRe
/-- The world of the texts -/
abbrev W0 : World U V := vW (also hostRe txt) cmps
/-- What a function of the same file does is taken from its own body. -/
def hostFns (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "is_HDN(_)", [t] => some (isHDN W0 t)
  | "liberal_is_HDN(_)", [t] => some (liberalIsHDN W0 t)
  | _, _ => none
table hostFns
abbrev W1 : World U V := vW (also hostFns (also hostRe txt)) cmps

theorem isIp_eq (t : T) : isIp t = (tailNum 46 t).isSome := by
  unfold isIp; rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact endsNum_iff (by decide) t
theorem truth_ip (t : T) : truthV (match tailNum 46 t with | some i => .mat t i t.length [] | none => .none) = isIp t := by
  rw [isIp_eq]; cases tailNum 46 t <;> rfl
theorem dot_cs : cs "." = [dot] := rfl

theorem isHDN_v (s : U) (t : T) : isHDN W0 (.str t) s = (.ok (.bool (decide (Hdn isIp t))), s) := by
  unfold isHDN
  run [truth_ip, dot_cs]
  cases h : isIp t with
  | true => simp [Hdn, h]
  | false =>
    cases t with
    | nil => simp [Hdn, h, cs]
    | cons c r =>
      obtain ⟨d, hd⟩ : ∃ d, (c :: r).getLast? = some d := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have h1 : (c :: r)[(((c :: r).length : Int) + (-1)).toNat]? = some d := by
        rw [← hd, List.getLast?_eq_getElem?]; congr 1; omega
      have h2 : (0 : Int) ≤ ((c :: r).length : Int) + (-1) := by simp; omega
      simp only [h1, h2, show ¬(0 : Int) ≤ -1 by omega, ite_true, ite_false, Int.le_refl, Int.toNat_zero, List.getElem?_cons_zero, pure_run]
      run [Int.reduceLE, List.getElem?_cons_zero]
      by_cases h3 : c = dot
      · subst h3; simp [Hdn, h, cs]
      · by_cases h4 : d = dot
        · subst h4; simp [Hdn, h, hd, h3, cs]
        · simp [Hdn, h, hd, h3, h4, cs]
theorem liberal_v (s : U) (t : T) : liberalIsHDN W0 (.str t) s = (.ok (.bool (decide ¬EndsNum 46 t)), s) := by
  unfold liberalIsHDN
  run [truth_ip]
  cases h : isIp t with
  | true => have : EndsNum 46 t := by simpa [isIp] using h
            simp [this]
  | false => have : ¬EndsNum 46 t := by simpa [isIp] using h
             simp [this]
theorem bound_tail (n c : Nat) (l : T) : List.drop (bound (n + 1) 1) (c :: l) = l := by
  unfold bound; rw [ite_eq_left (by omega), show min (1 : Int).toNat (n + 1) = 1 by simp]; rfl
instance (ip : T → Bool) (a b : T) : Decidable (Matches ip a b) :=
  decidable_of_iff (a = b ∨ (Hdn ip a ∧ ¬(rfind a b = -1 ∨ rfind a b = 0) ∧ b.head? = some dot ∧ Hdn ip b.tail)) (by
    unfold Matches; rw [rfind_pos]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    cases b with
    | nil => simp
    | cons c b => simp only [List.head?_cons, Option.some.injEq, List.tail_cons, List.cons.injEq]
                  constructor
                  · rintro ⟨rfl, h⟩; exact ⟨b, ⟨rfl, rfl⟩, h⟩
                  · rintro ⟨_, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩)
theorem domainMatch_v (s : U) (A B : T) : domainMatch W1 (.str A, .str B) s = (.ok (.bool (decide (Matches isIp (lower A) (lower B)))), s) := by
  unfold domainMatch
  run [isHDN_v, dot_cs]
  generalize lower A = a
  generalize lower B = b
  have hf := @rfind_pos a b
  by_cases h1 : a = b
  · simp [h1, Matches]
  by_cases h2 : Hdn isIp a
  · by_cases h3 : rfind a b = -1
    · have : ¬Matches isIp a b := by unfold Matches; rw [← hf]; simp [h1, h3]
      simp [h1, h2, h3, this]
    by_cases h4 : rfind a b = 0
    · have : ¬Matches isIp a b := by unfold Matches; rw [← hf]; simp [h1, h4]
      simp [h1, h2, h4, this]
    have hf' := hf.1 (by simp [h3, h4])
    cases b with
    | nil => have : ¬Matches isIp a [] := by unfold Matches; simp [h1]
             simp [h1, h2, h3, h4, this]
    | cons c b' =>
      by_cases h5 : c = dot
      · subst h5
        have : Matches isIp a (dot :: b') ↔ Hdn isIp b' := by
          unfold Matches; constructor
          · rintro (h | ⟨_, _, _, e, h⟩)
            · exact absurd h h1
            · cases e; exact h
          · intro h; exact .inr ⟨h2, hf', b', rfl, h⟩
        by_cases h6 : Hdn isIp b' <;> simp [h1, h2, h3, h4, h6, this, bound_tail]
      · have : ¬Matches isIp a (c :: b') := by unfold Matches; simp [h1, h5]
        simp [h1, h2, h3, h4, this]; intro h; exact absurd h.symm h5
  · have : ¬Matches isIp a b := by unfold Matches; simp [h1, h2]
    simp [h1, h2, this]
/-- What `user_domain_match` asks of the two texts in lower case: they are equal, or neither ends as an address does, `b` begins with a dot and `a` ends with `b`. -/
def UserMatches (a b : T) : Prop := a = b ∨ (¬EndsNum 46 a ∧ ¬EndsNum 46 b ∧ b.head? = some dot ∧ ∃ n, a = n ++ b)
instance (a b : T) : Decidable (UserMatches a b) :=
  decidable_of_iff (a = b ∨ (¬EndsNum 46 a ∧ ¬EndsNum 46 b ∧ b.head? = some dot ∧ b.isSuffixOf a = true)) (by
    unfold UserMatches; rw [List.isSuffixOf_iff_suffix]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩)
theorem starts_dot (b : T) : List.isPrefixOf [dot] b = decide (b.head? = some dot) := by
  cases b with
  | nil => rfl
  | cons c b => by_cases h : c = dot
                · subst h; simp
                · simp [List.isPrefixOf, h, beq_eq_false_iff_ne.2 (Ne.symm h)]
theorem userDomainMatch_v (s : U) (A B : T) : userDomainMatch W1 (.str A, .str B) s = (.ok (.bool (decide (UserMatches (lower A) (lower B)))), s) := by
  unfold userDomainMatch
  run [liberal_v, dot_cs, starts_dot]
  generalize lower A = a
  generalize lower B = b
  have hs : b.isSuffixOf a = true ↔ ∃ n, a = n ++ b := by
    rw [List.isSuffixOf_iff_suffix]; exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩
  have hu : decide (UserMatches a b) = (a == b || (!decide (EndsNum 46 a) && !decide (EndsNum 46 b) && decide (b.head? = some dot) && b.isSuffixOf a)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [decide_eq_true_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, hs, UserMatches, and_assoc]
  rw [hu]
  have hse : a = b → b.isSuffixOf a = true := fun h => hs.2 ⟨[], h⟩
  clear hs hu
  by_cases h4 : a = b
  · subst h4; rw [hse rfl]; by_cases h1 : EndsNum 46 a <;> by_cases h3 : a.head? = some dot <;> simp [h1, h3]
  by_cases h1 : EndsNum 46 a <;> by_cases h2 : EndsNum 46 b <;> by_cases h3 : b.head? = some dot <;> cases h5 : b.isSuffixOf a <;> simp_all
theorem sub_dot (b : T) : (0 : Int) ≤ find b [dot] ↔ dot ∈ b := by
  rcases @find_dot b with ⟨h1, h2⟩ | ⟨x, y, _, h1, h2⟩
  · rw [h2]; simp [h1]
  · rw [h2]; simp [h1]
/-- The reach of `h`: what follows its first dot, with that dot, if `h` is a host name and that has a dot in it or is `local`; else `h` -/
def reachOf (h : T) : T := if Hdn isIp h ∧ dot ∈ h ∧ (dot ∈ (h.dropWhile (· ≠ dot)).tail ∨ (h.dropWhile (· ≠ dot)).tail = cs "local") then h.dropWhile (· ≠ dot) else h
theorem reach_v (s : U) (h : T) : reach W1 (.str h) s = (.ok (.str (reachOf h)), s) := by
  unfold reach
  run [isHDN_v, dot_cs]
  rcases @find_dot h with ⟨hn, hf⟩ | ⟨a, b, ha, e, hf⟩
  · rw [hf]; simp [reachOf, hn, pure_run, sumE]
  · have hge : (0 : Int) ≤ find h [dot] := by rw [hf]; omega
    have hd : h.dropWhile (· ≠ dot) = dot :: b := by
      rw [e]; exact dropWhile_all (by intro x hx; simp; rintro rfl; exact ha hx) (by simp)
    have hdrop : h.drop (bound h.length (find h [dot] + 1)) = b := by
      have : bound h.length (find h [dot] + 1) = a.length + 1 := by
        unfold bound; rw [ite_eq_left (by omega), hf, e]; simp
      rw [this, e]; simp
    have hm : dot ∈ h := by rw [e]; simp
    simp only [ge_iff_le, hge, decide_true, ite_true, hdrop, sub_dot, reachOf, hd, List.tail_cons, hm, true_and]
    by_cases h1 : Hdn isIp h <;> by_cases h2 : dot ∈ b <;> by_cases h3 : b = cs "local" <;> simp [h1, h2, h3, pure_run, sumE]
end PyLean.CoreLibs.ValMod
