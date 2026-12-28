import PyLean.CoreLibs.NetMod.LawWorld
import PyLean.CoreLibs.NetMod.CjWords

/-! The law of `is_HDN`, `domain_match` and `reach` -/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

variable {R U : Type}

/-- The world of texts in which `IPV4_RE.search(t)` finds something just if `ip t` -/
def hW (lo : T → T) (ip : T → Bool) : World U (P R) := calling (pW lo) "IPV4_RE.search(_)" fun a => match a with | [.str t] => return if ip t = true then .name "match" else .none | _ => unmodelled
/-- `is_HDN` is the body of `is_HDN`. -/
def hW' (lo : T → T) (ip : T → Bool) : World U (P R) := calling (hW lo ip) "is_HDN(_)" fun a => match a with | [t] => isHDN (hW lo ip) t | _ => unmodelled
def dot : Nat := 46
/-- A host name, no address: not empty, and '.' neither first nor last -/
def Hdn (ip : T → Bool) (t : T) : Prop := ip t = false ∧ t ≠ [] ∧ t.head? ≠ some dot ∧ t.getLast? ≠ some dot
instance (ip : T → Bool) (t : T) : Decidable (Hdn ip t) := by unfold Hdn; infer_instance
/-- What `domain_match` asks of the two names in lower case -/
def Matches (ip : T → Bool) (a b : T) : Prop := a = b ∨ (Hdn ip a ∧ (∃ n r, n ≠ [] ∧ a = n ++ b ++ r) ∧ ∃ b', b = dot :: b' ∧ Hdn ip b')
/-- `h` is `a.b` with no '.' in `a` -/
def Reaches (ip : T → Bool) (h b : T) : Prop := (∃ a, dot ∉ a ∧ h = a ++ dot :: b) ∧ Hdn ip h ∧ (dot ∈ b ∨ b = cs "local")
def HostLaw : Prop := ∀ {R U : Type} (lo : T → T) (ip : T → Bool) (s : U),
  (∀ t, ∃ b, isHDN (hW lo ip) (.str t : P R) s = (.ok (.bool b), s) ∧ (b = true ↔ Hdn ip t)) ∧
  (∀ A B, ∃ b, domainMatch (hW' lo ip) ((.str A, .str B) : P R × P R) s = (.ok (.bool b), s) ∧ (b = true ↔ Matches ip (lo A) (lo B))) ∧
  (∀ h, ∃ r, reach (hW' lo ip) (.str h : P R) s = (.ok (.str r), s) ∧ (∀ b, Reaches ip h b → r = dot :: b) ∧ ((∀ b, ¬Reaches ip h b) → r = h)) ∧
  (∀ h b, Reaches ip h b → Hdn ip b → Matches ip h (dot :: b))

theorem at_iff {sub s : T} {i : Nat} (hi : i ≤ s.length) : At sub s i = true ↔ ∃ n r, n.length = i ∧ s = n ++ sub ++ r := by
  unfold At; rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨s.take i, r, by simp [hi], by rw [List.append_assoc, hr, List.take_append_drop]⟩
  · rintro ⟨n, r, rfl, rfl⟩
    exact ⟨r, by simp [List.append_assoc]⟩
theorem rfind_pos {s sub : T} : (¬(rfind s sub = -1 ∨ rfind s sub = 0)) ↔ ∃ n r, n ≠ [] ∧ s = n ++ sub ++ r := by
  unfold rfind
  cases h : (List.range (s.length + 1)).reverse.find? (At sub s) with
  | none =>
    simp only [foundAt, true_or, not_true, false_iff]
    rintro ⟨n, r, hn, e⟩
    rw [List.find?_eq_none] at h
    have hl : n.length ≤ s.length := by rw [e]; simp
    exact h n.length (by simp; omega) ((at_iff hl).2 ⟨n, r, rfl, e⟩)
  | some i =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp at hm
    have hi : i ≤ s.length := by omega
    obtain ⟨n, r, hn, e⟩ := (at_iff hi).1 hp
    simp only [foundAt]
    constructor
    · intro h0; exact ⟨n, r, by intro x; subst x; simp at hn; omega, e⟩
    · rintro ⟨n', r', hn', e'⟩ h0
      have i0 : i = 0 := by omega
      subst i0
      -- a later place would have been found before
      rw [List.find?_eq_some_iff_append] at h
      obtain ⟨_, as', bs, hab, hall⟩ := h
      have hl : n'.length ≤ s.length := by rw [e']; simp
      have hmem : n'.length ∈ (List.range (s.length + 1)).reverse := by simp; omega
      have h0' : (List.range (s.length + 1)).reverse = (List.range s.length).reverse.map (· + 1) ++ [0] := by
        rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]
      have hpos : 0 < n'.length := List.length_pos_iff.2 hn'
      rw [hab] at hmem
      have : n'.length ∈ as' := by
        have hbs : bs = [] := by
          have hc := congrArg List.reverse hab
          simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] at hc
          cases hb : bs.reverse with
          | nil => simpa using hb
          | cons x xs =>
            rw [hb, List.range_succ_eq_map] at hc
            simp only [List.cons_append, List.cons.injEq] at hc
            obtain ⟨hx, hr⟩ := hc
            have : (0 : Nat) ∈ (List.range s.length).map Nat.succ := by rw [hr]; simp
            simp at this
        subst hbs
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact h
        · omega
      have := hall _ this
      rw [(at_iff hl).2 ⟨n', r', rfl, e'⟩] at this
      simp at this
theorem find_dot {s : T} : (dot ∉ s ∧ find s [dot] = -1) ∨ ∃ a b, dot ∉ a ∧ s = a ++ dot :: b ∧ find s [dot] = a.length := by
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
theorem ite_run {α : Type} {c : Prop} [Decidable c] {a b : M U (P R) α} {s : U} : (if c then a else b) s = if c then a s else b s := by split <;> rfl
section
variable (lo : T → T) (ip : T → Bool) (s : U) (t u : T) (a b : P R) (i j : Int) (x : Bool) (n : String)
theorem w_str : ((hW lo ip : World U (P R))).s n = .str (cs n) ∧ ((hW' lo ip : World U (P R))).s n = .str (cs n) := ⟨rfl, rfl⟩
theorem w_bool : ((hW lo ip : World U (P R))).bool x = .bool x ∧ ((hW' lo ip : World U (P R))).bool x = .bool x := ⟨rfl, rfl⟩
theorem w_int : ((hW lo ip : World U (P R))).int i = .int i ∧ ((hW' lo ip : World U (P R))).int i = .int i := ⟨rfl, rfl⟩
theorem w_truth : (hW lo ip).truth a s = (.ok (truthP a), s) ∧ (hW' lo ip).truth a s = (.ok (truthP a), s) := ⟨rfl, rfl⟩
theorem w_ip : (hW lo ip).call "IPV4_RE.search(_)" [.str t] s = (.ok (if ip t = true then (.name "match" : P R) else .none), s) := by
  show (pure _ : M U (P R) (P R)) s = _; rfl
theorem w_eqs : (hW lo ip).test "_ == _" [(.str t : P R), .str u] s = (.ok (t == u), s) ∧ (hW' lo ip).test "_ == _" [(.str t : P R), .str u] s = (.ok (t == u), s) := ⟨rfl, rfl⟩
theorem w_eqi : (hW' lo ip).test "_ == _" [(.int i : P R), .int j] s = (.ok (i == j), s) := rfl
theorem w_ge : (hW' lo ip).test "_ >= _" [(.int i : P R), .int j] s = (.ok (decide (i ≥ j)), s) := rfl
theorem w_lower : (hW' lo ip).call "_.lower()" [(.str t : P R)] s = (.ok (.str (lo t)), s) := rfl
theorem w_find : (hW' lo ip).call "_.find(_)" [(.str t : P R), .str u] s = (.ok (.int (find t u)), s) := rfl
theorem w_rfind : (hW' lo ip).call "_.rfind(_)" [(.str t : P R), .str u] s = (.ok (.int (rfind t u)), s) := rfl
theorem w_starts : (hW' lo ip).call "_.startswith(_)" [(.str t : P R), .str u] s = (.ok (.bool (u.isPrefixOf t)), s) := rfl
theorem w_adds : (hW' lo ip).call "_ + _" [(.str t : P R), .str u] s = (.ok (.str (t ++ u)), s) := rfl
theorem w_addi : (hW' lo ip).call "_ + _" [(.int i : P R), .int j] s = (.ok (.int (i + j)), s) := rfl
theorem w_from (h : 0 ≤ i) : (hW' lo ip).call "_[_:]" [(.str t : P R), .int i] s = (.ok (.str (t.drop i.toNat)), s) := by
  show (if 0 ≤ i then (pure _ : M U (P R) (P R)) else unmodelled) s = _; rw [if_pos h]; rfl
theorem w_first {c : Nat} {r : T} : (hW lo ip).call "_[_]" [(.str (c :: r) : P R), .int 0] s = (.ok (.str [c]), s) := rfl
theorem w_last {d : Nat} (h : t.getLast? = some d) : (hW lo ip).call "_[_]" [(.str t : P R), .int (-1)] s = (.ok (.str [d]), s) := by
  have : t[((t.length : Int) + (-1)).toNat]? = some d := by rw [← h, List.getLast?_eq_getElem?]; congr 1; omega
  show (match (if (0 : Int) ≤ -1 then t[(-1 : Int).toNat]? else t[((t.length : Int) + (-1)).toNat]?) with | some c => (pure (.str [c]) : M U (P R) (P R)) | none => raise (.exc "IndexError" [])) s = _
  rw [if_neg (by omega), this]; rfl
end
theorem isHDN_run (lo : T → T) (ip : T → Bool) (s : U) (t : T) : isHDN (hW lo ip) (.str t : P R) s = (.ok (.bool (decide (Hdn ip t))), s) := by
  unfold isHDN
  simp only [bind_run, joined, w_ip, w_truth, w_eqs, w_str, w_bool, w_int, ite_run, pure_run]
  cases h : ip t with
  | true => simp [truthP, Hdn, h]
  | false =>
    cases t with
    | nil => simp [truthP, Hdn, h, cs]
    | cons c r =>
      obtain ⟨d, hd⟩ : ∃ d, (c :: r).getLast? = some d := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      simp only [w_first, w_last _ _ _ _ hd, w_eqs]
      by_cases h1 : c = dot
      · subst h1; simp [truthP, Hdn, h, cs, dot]
      · by_cases h2 : d = dot
        · subst h2; simp [truthP, Hdn, h, hd, h1, cs]; simp [dot] at *
        · simp [truthP, Hdn, h, hd, h1, h2, cs]; simp [dot] at *; simp [h1, h2]
theorem w_hdn (lo : T → T) (ip : T → Bool) (s : U) (t : T) : (hW' lo ip).call "is_HDN(_)" [(.str t : P R)] s = (.ok (.bool (decide (Hdn ip t))), s) := isHDN_run lo ip s t
theorem domainMatch_run (lo : T → T) (ip : T → Bool) (s : U) (A B : T) : ∃ b, domainMatch (hW' lo ip) ((.str A, .str B) : P R × P R) s = (.ok (.bool b), s) ∧ (b = true ↔ Matches ip (lo A) (lo B)) := by
  unfold domainMatch
  simp only [bind_run, joined, w_truth, w_eqs, w_eqi, w_str, w_bool, w_int, ite_run, pure_run, w_lower, w_hdn, w_rfind, w_starts, truthP]
  generalize lo A = a
  generalize lo B = b
  have hf := @rfind_pos a b
  unfold Matches
  by_cases h1 : a = b
  · exact ⟨true, by simp [h1], by simp [h1]⟩
  by_cases h2 : ¬Hdn ip a
  · exact ⟨false, by simp [h1, h2], by simp [h1, h2]⟩
  have h2 := Decidable.not_not.1 h2
  by_cases h3 : rfind a b = -1
  · exact ⟨false, by simp [h1, h2, h3], by rw [← hf]; simp [h1, h3]⟩
  by_cases h4 : rfind a b = 0
  · exact ⟨false, by simp [h1, h2, h4], by rw [← hf]; simp [h1, h4]⟩
  have hf' := hf.1 (by simp [h3, h4])
  cases b with
  | nil => exact ⟨false, by simp [h1, h2, h3, h4, cs], by simp [h1]⟩
  | cons c b' =>
    by_cases h5 : c = dot
    · subst h5
      refine ⟨decide (Hdn ip b'), ?_, ⟨fun h => .inr ⟨h2, hf', b', rfl, by simpa using h⟩, fun h => ?_⟩⟩
      rotate_left
      · rcases h with h | ⟨_, _, b'', e, h⟩
        · exact absurd h h1
        · simp only [List.cons.injEq, true_and] at e; subst e; simpa using h
      by_cases h6 : Hdn ip b' <;> simp [h1, h2, h3, h4, h6, cs, dot, w_from, w_hdn] <;> simp_all [dot]
    · refine ⟨false, ?_, by simp [h1, h5]⟩
      simp [h1, h2, h3, h4, cs]; simp [dot] at h5; intro h; exact absurd h.symm h5
theorem reach_run (lo : T → T) (ip : T → Bool) (s : U) (h : T) :
    ∃ r, reach (hW' lo ip) (.str h : P R) s = (.ok (.str r), s) ∧ (∀ b, Reaches ip h b → r = dot :: b) ∧ ((∀ b, ¬Reaches ip h b) → r = h) := by
  unfold reach
  have dcs : cs "." = [dot] := rfl
  simp only [bind_run, joined, w_truth, w_eqs, w_ge, w_str, w_bool, w_int, ite_run, pure_run, w_find, dcs]
  rcases @find_dot h with ⟨hn, hf⟩ | ⟨a, b, ha, e, hf⟩
  · refine ⟨h, by rw [hf]; simp [sumE, pure_run], ?_, fun _ => rfl⟩
    rintro b ⟨⟨a, _, e⟩, _⟩; exact absurd (by rw [e]; simp) hn
  · have hge : (0 : Int) ≤ find h [dot] := by rw [hf]; omega
    have hdrop : h.drop (find h [dot] + 1).toNat = b := by
      have : (find h [dot] + 1).toNat = a.length + 1 := by rw [hf]; omega
      rw [this, e]; simp
    have huniq : ∀ b', Reaches ip h b' → b' = b := by
      rintro b' ⟨⟨a', ha', e'⟩, _⟩
      have h1 : a'.length = a.length := by
        rcases Nat.lt_trichotomy a'.length a.length with g | g | g
        · exfalso; apply ha
          have : h[a'.length]? = some dot := by rw [e']; simp
          rw [e, List.getElem?_append_left g] at this; exact List.mem_of_getElem? this
        · exact g
        · exfalso; apply ha'
          have : h[a.length]? = some dot := by rw [e]; simp
          rw [e', List.getElem?_append_left g] at this; exact List.mem_of_getElem? this
      have := (List.append_inj (e'.symm.trans e) h1).2
      simpa using this
    have hb : (0 ≤ find b [dot]) ↔ dot ∈ b := by
      rcases @find_dot b with ⟨h1, h2⟩ | ⟨x, y, _, h1, h2⟩
      · rw [h2]; simp [h1]
      · rw [h2]; simp [h1]
    simp only [ge_iff_le, hge, decide_true, if_true, w_addi, w_from _ _ _ _ _ (show (0 : Int) ≤ find h [dot] + 1 by omega), hdrop, w_find, w_ge, w_hdn, w_truth, truthP, w_eqs, w_adds]
    by_cases h1 : Hdn ip h
    · by_cases h2 : dot ∈ b ∨ b = cs "local"
      · refine ⟨dot :: b, ?_, fun b' hr => by rw [huniq b' hr], fun hno => absurd ⟨⟨a, ha, e⟩, h1, h2⟩ (hno b)⟩
        by_cases h3 : dot ∈ b
        · simp [h1, hb.2 h3, sumE, pure_run]
        · have h4 := h2.resolve_left h3
          have h5 : ¬ 0 ≤ find b [dot] := fun x => h3 (hb.1 x)
          simp [h1, h5, sumE, pure_run]; simp [h4]; rfl
      · refine ⟨h, ?_, fun b' hr => absurd (huniq b' hr ▸ hr).2.2 h2, fun _ => rfl⟩
        have h5 : ¬ 0 ≤ find b [dot] := fun x => h2 (.inl (hb.1 x))
        have h6 : ¬ b = cs "local" := fun x => h2 (.inr x)
        simp [h1, h5, h6, sumE, pure_run]
    · refine ⟨h, ?_, fun b' hr => absurd hr.2.1 h1, fun _ => rfl⟩
      simp [h1, sumE, pure_run]
theorem reach_form {ip : T → Bool} {h b : T} (hr : Reaches ip h b) : ∃ n r, n ≠ [] ∧ h = n ++ (dot :: b) ++ r := by
  obtain ⟨⟨a, _, e⟩, h1, _⟩ := hr
  refine ⟨a, [], ?_, by simp [e]⟩
  rintro rfl; exact h1.2.2.1 (by rw [e]; rfl)
theorem hostLaw_proven : HostLaw := fun lo ip s => ⟨fun t => ⟨_, isHDN_run lo ip s t, by simp⟩, domainMatch_run lo ip s, reach_run lo ip s, fun h b hr hb => .inr ⟨hr.2.1, reach_form hr, b, rfl, hb⟩⟩
end PyLean.CoreLibs.NetMod
