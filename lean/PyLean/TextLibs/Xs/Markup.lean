import PyLean.TextLibs.Xs.Servers
import PyLean.TextLibs.Pyd.Markup

/-! Lib/xmlrpc/server.py: ServerHTMLDoc.markup (:709-746), with its law. The pattern is not that of pydoc: it ends in `\b`, so that a find may be shorter than its characters allow, and a name may have dots. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### What the pattern finds -/
def lastWord (a : T) : Bool := (a.getLast?.map wordC).getD false
def headWord (u : T) : Bool := (u.head?.map wordC).getD false
/-- `\b` between a, whose last character counts, and u: one side of it is a character of a word, and the other side is none or is not there. -/
def Edge (a u : T) : Prop := lastWord a ≠ headWord u
instance {a u} : Decidable (Edge a u) := inferInstanceAs (Decidable (_ ≠ _))
/-- a is the longest front of t that has only characters of p and that ok allows, before the rest u: what a greedy `[..]+` leaves after it has gone back as far as what follows in the pattern makes it go. -/
def Longest (p : Nat → Bool) (ok : T → T → Prop) (t a u : T) : Prop := t = a ++ u ∧ (∀ c ∈ a, p c = true) ∧ ok a u ∧ ∀ b v, t = b ++ v → (∀ c ∈ b, p c = true) → ok b v → b.length ≤ a.length
def cutAt (ok : T → T → Prop) [∀ a u, Decidable (ok a u)] (t : T) : Nat → Option T
  | 0 => if ok [] t then some [] else none
  | n + 1 => if ok (t.take (n + 1)) (t.drop (n + 1)) then some (t.take (n + 1)) else cutAt ok t n
def longest (p : Nat → Bool) (ok : T → T → Prop) [∀ a u, Decidable (ok a u)] (t : T) : Option T := cutAt ok t (t.takeWhile p).length
theorem cutAt_some {ok : T → T → Prop} [∀ a u, Decidable (ok a u)] {t a : T} : ∀ {n}, n ≤ t.length → cutAt ok t n = some a → ∃ m ≤ n, a = t.take m ∧ ok (t.take m) (t.drop m) ∧ ∀ k ≤ n, ok (t.take k) (t.drop k) → k ≤ m
  | 0, _, h => by
    unfold cutAt at h; split at h
    · rename_i q; cases h; exact ⟨0, Nat.le_refl _, rfl, q, fun k hk _ => hk⟩
    · cases h
  | n + 1, l, h => by
    unfold cutAt at h; split at h
    · rename_i q; cases h; exact ⟨n + 1, Nat.le_refl _, rfl, q, fun k hk _ => hk⟩
    · rename_i q; obtain ⟨m, hm, e, o, g⟩ := cutAt_some (Nat.le_of_succ_le l) h
      exact ⟨m, Nat.le_succ_of_le hm, e, o, fun k hk ho => by rcases Nat.lt_or_eq_of_le hk with r | r
                                                              · exact g k (Nat.lt_succ_iff.1 r) ho
                                                              · subst r; exact absurd ho q⟩
theorem cutAt_none {ok : T → T → Prop} [∀ a u, Decidable (ok a u)] {t : T} : ∀ {n}, cutAt ok t n = none → ∀ k ≤ n, ¬ok (t.take k) (t.drop k)
  | 0, h, k, hk => by
    unfold cutAt at h; split at h
    · cases h
    · rename_i q; cases Nat.le_zero.1 hk; exact q
  | n + 1, h, k, hk => by
    unfold cutAt at h; split at h
    · cases h
    · rename_i q; rcases Nat.lt_or_eq_of_le hk with r | r
      · exact cutAt_none h k (Nat.lt_succ_iff.1 r)
      · subst r; exact q
theorem front_run {p : Nat → Bool} {b v : T} (h : ∀ c ∈ b, p c = true) : b.length ≤ ((b ++ v).takeWhile p).length := by
  rw [List.takeWhile_append_of_pos h, List.length_append]; exact Nat.le_add_right _ _
theorem run_all {p : Nat → Bool} {t : T} {m} (h : m ≤ (t.takeWhile p).length) : ∀ c ∈ t.take m, p c = true := by
  intro c hc
  have : t.take m = (t.takeWhile p).take m := by
    conv => lhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := t)]
    exact List.take_append_of_le_length h
  rw [this] at hc; exact mem_takeWhile (List.mem_of_mem_take hc)
theorem longest_iff {p ok} [∀ a u, Decidable (ok a u)] {t a : T} : (∃ u, Longest p ok t a u) ↔ longest p ok t = some a := by
  have le : (t.takeWhile p).length ≤ t.length := (List.takeWhile_prefix p).length_le
  constructor
  · rintro ⟨u, rfl, h1, h2, h3⟩
    have ha : a.length ≤ ((a ++ u).takeWhile p).length := front_run h1
    cases q : longest p ok (a ++ u) with
    | none => exact absurd (by simpa using h2) (cutAt_none q a.length ha)
    | some b =>
      obtain ⟨m, hm, rfl, o, g⟩ := cutAt_some le q
      have l1 := g a.length ha (by simpa using h2)
      have l2 := h3 _ _ (List.take_append_drop m (a ++ u)).symm (run_all hm) o
      rw [List.length_take, Nat.min_eq_left (Nat.le_trans hm le)] at l2
      have : m = a.length := Nat.le_antisymm l2 l1
      subst this; simp
  · intro q
    obtain ⟨m, hm, rfl, o, g⟩ := cutAt_some le q
    refine ⟨t.drop m, (List.take_append_drop m t).symm, run_all hm, o, fun b v e hb ho => ?_⟩
    subst e
    rw [List.length_take, Nat.min_eq_left (Nat.le_trans hm le)]
    exact g b.length (front_run hb) (by simpa using ho)

/-- `\S+[\w/]\b`: two characters or more, the last one of a word or a slash -/
def UrlEnds (a u : T) : Prop := 2 ≤ a.length ∧ (∃ c, a.getLast? = some c ∧ urlEnd c = true) ∧ Edge a u
instance {a u} : Decidable (UrlEnds a u) := by
  unfold UrlEnds
  have : Decidable (∃ c, a.getLast? = some c ∧ urlEnd c = true) := decidable_of_iff ((a.getLast?.map urlEnd) = some true) (by simp)
  infer_instance
/-- One character or more, and `\b` -/
def Ends (a u : T) : Prop := a ≠ [] ∧ Edge a u
instance {a u} : Decidable (Ends a u) := inferInstanceAs (Decidable (_ ∧ _))
/-- `(?:\w|\.)` -/
def nameC (c : Nat) : Bool := wordC c || c == 46
/-- `(http|https|ftp)://\S+[\w/]\b` -/
def IsUrl (t : T) (k : Tok) : Prop := ∃ p ∈ [cs "http", cs "https", cs "ftp"], ∃ r a u, t = p ++ (cs "://" ++ r) ∧ Longest nonSpace UrlEnds r a u ∧ k = .url (p ++ (cs "://" ++ a))
/-- `NAME[- ]?(\d+)\b` -/
def IsNum (p : T) (f : T → T → Tok) (t : T) (k : Tok) : Prop := ∃ q ∈ [[], cs "-", cs " "], ∃ r d u, t = p ++ (q ++ r) ∧ Longest UnicodeObj.isDecimalDigit Ends r d u ∧ k = f (p ++ (q ++ d)) d
/-- `self\.` and then a name, `((?:\w|\.)+)\b` -/
def IsOwn (t : T) (k : Tok) : Prop := ∃ r n u, t = cs "self." ++ r ∧ Longest nameC Ends r n u ∧ k = .own n
def IsName (t : T) (k : Tok) : Prop := ∃ n u, Longest nameC Ends t n u ∧ k = .name n
/-- `A|B` -/
def Or (A B : Tok → Prop) (k : Tok) : Prop := A k ∨ (¬∃ j, A j) ∧ B k
/-- What the pattern takes at the start of t, behind its first `\b`: the first of the five that is there -/
def Takes (t : T) : Tok → Prop := Or (IsUrl t) (Or (IsNum (cs "RFC") .rfc t) (Or (IsNum (cs "PEP") .pep t) (Or (IsOwn t) (IsName t))))

def takeUrl (t : T) : List String → Option Tok
  | [] => none
  | p :: l => ((cutP (cs p ++ cs "://") t).bind fun r => (longest nonSpace UrlEnds r).map fun a => Tok.url (cs p ++ (cs "://" ++ a))).or (takeUrl t l)
def takeNum (p : T) (f : T → T → Tok) (t : T) : Option Tok := (cutP p t).bind fun r => (longest UnicodeObj.isDecimalDigit Ends (r.drop (sepOf r).length)).map fun d => f (p ++ (sepOf r ++ d)) d
def takeOwn (t : T) : Option Tok := (cutP (cs "self.") t).bind fun r => (longest nameC Ends r).map .own
def takes (t : T) : Option Tok := (takeUrl t ["http", "https", "ftp"]).or ((takeNum (cs "RFC") .rfc t).or ((takeNum (cs "PEP") .pep t).or ((takeOwn t).or ((longest nameC Ends t).map .name))))

theorem or_some {A B : Tok → Prop} {o q : Option Tok} (h1 : ∀ k, A k ↔ o = some k) (h2 : ∀ k, B k ↔ q = some k) (k) : Or A B k ↔ o.or q = some k := by
  unfold Or; cases o with
  | none => simp only [h1, h2, Option.none_or, reduceCtorEq, false_or, exists_false, not_false_eq_true, true_and]
  | some a => simp only [h1, Option.some_or]; exact ⟨fun h => h.elim id fun h => absurd ⟨a, rfl⟩ h.1, .inl⟩
theorem url_iff {t k} : IsUrl t k ↔ takeUrl t ["http", "https", "ftp"] = some k := by
  have one : ∀ p : String, (∃ r a u, t = cs p ++ (cs "://" ++ r) ∧ Longest nonSpace UrlEnds r a u ∧ k = .url (cs p ++ (cs "://" ++ a))) ↔
      ((cutP (cs p ++ cs "://") t).bind fun r => (longest nonSpace UrlEnds r).map fun a => Tok.url (cs p ++ (cs "://" ++ a))) = some k := fun p => by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, cutP_iff, ← longest_iff, List.append_assoc]
    exact ⟨fun ⟨r, a, u, h1, h2, h3⟩ => ⟨r, h1, a, ⟨u, h2⟩, h3.symm⟩, fun ⟨r, h1, a, ⟨u, h2⟩, h3⟩ => ⟨r, a, u, h1, h2, h3.symm⟩⟩
  have sep : ∀ (p q : String) (r r' : T), cs p ++ (cs "://" ++ r) = cs q ++ (cs "://" ++ r') → (p = "http" ∨ p = "https" ∨ p = "ftp") → (q = "http" ∨ q = "https" ∨ q = "ftp") → p = q := by
    rintro p q r r' h (rfl | rfl | rfl) (rfl | rfl | rfl) <;> first | rfl | (exfalso; revert h; simp [cs])
  have key : ∀ (o1 o2 o3 : Option Tok), (o1 = some k ∨ o2 = some k ∨ o3 = some k) → (∀ a b, o1 = some a → o2 = some b → False) → (∀ a b, o1 = some a → o3 = some b → False) → (∀ a b, o2 = some a → o3 = some b → False) → o1.or (o2.or (o3.or none)) = some k := by
    rintro (_ | a) (_ | b) (_ | c) h h1 h2 h3 <;> simp_all
  have back : ∀ (o1 o2 o3 : Option Tok), o1.or (o2.or (o3.or none)) = some k → (o1 = some k ∨ o2 = some k ∨ o3 = some k) := by
    rintro (_ | a) (_ | b) (_ | c) h <;> simp_all
  have cl : ∀ (p q : String) (a b : Tok), (p = "http" ∨ p = "https" ∨ p = "ftp") → (q = "http" ∨ q = "https" ∨ q = "ftp") → p ≠ q →
      ((cutP (cs p ++ cs "://") t).bind fun r => (longest nonSpace UrlEnds r).map fun a => Tok.url (cs p ++ (cs "://" ++ a))) = some a →
      ((cutP (cs q ++ cs "://") t).bind fun r => (longest nonSpace UrlEnds r).map fun a => Tok.url (cs q ++ (cs "://" ++ a))) = some b → False := fun p q a b hp hq n h1 h2 => by
    obtain ⟨r, e, _⟩ := Option.bind_eq_some_iff.1 h1; obtain ⟨r', e', _⟩ := Option.bind_eq_some_iff.1 h2
    rw [cutP_iff, List.append_assoc] at e e'; exact n (sep p q r r' (e.symm.trans e') hp hq)
  unfold IsUrl; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, one, takeUrl]
  exact ⟨fun h => key _ _ _ h (fun a b => cl _ _ a b (by simp) (by simp) (by decide)) (fun a b => cl _ _ a b (by simp) (by simp) (by decide)) (fun a b => cl _ _ a b (by simp) (by simp) (by decide)), back _ _ _⟩
theorem longest_head {p ok} {r d u : T} (h : Longest p ok r d u) (ne : d ≠ []) : ∃ c z, r = c :: z ∧ p c = true := by
  obtain ⟨rfl, h, _⟩ := h
  cases d with
  | nil => exact absurd rfl ne
  | cons c z => exact ⟨c, z ++ u, rfl, h c (List.mem_cons_self ..)⟩
theorem num_iff {p : T} {f : T → T → Tok} {t k} : IsNum p f t k ↔ takeNum p f t = some k := by
  unfold IsNum takeNum
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, cutP_iff, ← longest_iff]
  constructor
  · rintro ⟨q, hq, r, d, u, rfl, h, rfl⟩
    have e : sepOf (q ++ r) = q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · obtain ⟨c, z, rfl, hc⟩ := longest_head h h.2.2.1.1
        show sepOf (c :: z) = []
        unfold sepOf; split
        · rename_i q; cases q; exact absurd hc (by decide +kernel)
        · rename_i q; cases q; exact absurd hc (by decide +kernel)
        · rfl
      · rfl
      · rfl
    exact ⟨q ++ r, rfl, d, ⟨u, by rw [e, List.drop_left]; exact h⟩, by rw [e]⟩
  · rintro ⟨r, rfl, d, ⟨u, h⟩, rfl⟩
    have e : r = sepOf r ++ r.drop (sepOf r).length := by unfold sepOf; split <;> rfl
    exact ⟨sepOf r, by unfold sepOf; split <;> decide, r.drop (sepOf r).length, d, u, by rw [← e], h, rfl⟩
theorem ownS_iff {t k} : IsOwn t k ↔ takeOwn t = some k := by
  unfold IsOwn takeOwn; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, cutP_iff, ← longest_iff]
  exact ⟨fun ⟨r, a, u, h1, h2, h3⟩ => ⟨r, h1, a, ⟨u, h2⟩, h3.symm⟩, fun ⟨r, h1, a, ⟨u, h2⟩, h3⟩ => ⟨r, a, u, h1, h2, h3.symm⟩⟩
theorem name_iff {t k} : IsName t k ↔ (longest nameC Ends t).map .name = some k := by
  unfold IsName; simp only [Option.map_eq_some_iff, ← longest_iff]
  exact ⟨fun ⟨a, u, h2, h3⟩ => ⟨a, ⟨u, h2⟩, h3.symm⟩, fun ⟨a, ⟨u, h2⟩, h3⟩ => ⟨a, u, h2, h3.symm⟩⟩
theorem takes_iff {t k} : Takes t k ↔ takes t = some k := or_some (fun _ => url_iff) (or_some (fun _ => num_iff) (or_some (fun _ => num_iff) (or_some (fun _ => ownS_iff) fun _ => name_iff))) k
/-- What is taken stands at the start of the text and is not empty. -/
theorem takes_front {t k} (h : Takes t k) : ∃ u, t = k.all ++ u ∧ k.all ≠ [] := by
  rcases h with ⟨p, hp, r, a, u, rfl, ⟨rfl, _⟩, rfl⟩ | ⟨_, ⟨q, hq, r, d, u, rfl, ⟨rfl, _, h, _⟩, rfl⟩ | ⟨_, ⟨q, hq, r, d, u, rfl, ⟨rfl, _, h, _⟩, rfl⟩ | ⟨_, ⟨r, n, u, rfl, ⟨rfl, _⟩, rfl⟩ | ⟨_, n, u, ⟨rfl, _, h, _⟩, rfl⟩⟩⟩⟩
  · exact ⟨u, by simp [Tok.all], by simp [Tok.all, cs]⟩
  · exact ⟨u, by simp [Tok.all], by simp [Tok.all, cs]⟩
  · exact ⟨u, by simp [Tok.all], by simp [Tok.all, cs]⟩
  · exact ⟨u, by simp [Tok.all], by simp [Tok.all, cs]⟩
  · exact ⟨u, rfl, h.1⟩

/-! ### The search from left to right -/
/-- The pattern matches at the start of t; prev says whether the character before it is one of a word. -/
def Match (prev : Bool) (t : T) (k : Tok) : Prop := prev ≠ headWord t ∧ Takes t k
def matchAt (prev : Bool) (t : T) : Option Tok := if prev ≠ headWord t then takes t else none
theorem match_iff {prev t k} : Match prev t k ↔ matchAt prev t = some k := by
  unfold Match matchAt; rw [takes_iff]; by_cases h : prev ≠ headWord t
  · rw [if_pos h]; exact ⟨fun q => q.2, fun q => ⟨h, q⟩⟩
  · rw [if_neg h]; exact ⟨fun q => absurd q.1 h, fun q => by cases q⟩
/-- t is taken apart: a find is the first place where the pattern matches, and what it takes there; the search goes on behind it, where the last character of the find still counts for `\b`. -/
def Finds : Bool → T → List (T × Tok × T) → T → Prop
  | prev, t, [], last => last = t ∧ ∀ a b j, t = a ++ b → ¬Match (after prev a) b j
  | prev, t, (pre, k, post) :: l, last => t = pre ++ (k.all ++ post) ∧ Match (after prev pre) (k.all ++ post) k ∧ (∀ a b j, t = a ++ b → a.length < pre.length → ¬Match (after prev a) b j) ∧ Finds (lastWord k.all) post l last
def firstAt : Bool → T → Option (T × Tok × T)
  | _, [] => none
  | prev, c :: r => match matchAt prev (c :: r) with
    | some k => some ([], k, (c :: r).drop k.all.length)
    | none => (firstAt (wordC c) r).map fun x => (c :: x.1, x.2)
def scanS : Nat → Bool → T → List (T × Tok × T) × T
  | 0, _, t => ([], t)
  | n + 1, prev, t => match firstAt prev t with
    | none => ([], t)
    | some (pre, k, post) => let q := scanS n (lastWord k.all) post; ((pre, k, post) :: q.1, q.2)
theorem no_empty {prev j} : ¬Match prev [] j := fun h => by obtain ⟨u, e, n⟩ := takes_front h.2; exact n (List.append_eq_nil_iff.1 e.symm).1
theorem firstAt_some : ∀ {t prev pre k post}, firstAt prev t = some (pre, k, post) → t = pre ++ (k.all ++ post) ∧ Match (after prev pre) (k.all ++ post) k ∧ ∀ a b j, t = a ++ b → a.length < pre.length → ¬Match (after prev a) b j
  | [], _, _, _, _, h => by cases h
  | c :: r, prev, pre, k, post, h => by
    unfold firstAt at h
    split at h
    · rename_i q; cases h
      have m := match_iff.2 q; obtain ⟨u, e, _⟩ := takes_front m.2
      have d : (c :: r).drop k.all.length = u := by rw [e]; simp
      rw [d]; exact ⟨e, by rw [← e]; exact m, fun a b _ _ l => absurd l (Nat.not_lt_zero _)⟩
    · rename_i q
      obtain ⟨⟨p, k', p'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
      obtain ⟨g1, g2, g3⟩ := firstAt_some h1
      refine ⟨by rw [g1]; rfl, by rw [after_cons]; exact g2, fun a b j e l => ?_⟩
      cases a with
      | nil => cases e; intro m; have := match_iff.1 m; rw [show after prev [] = prev from rfl, q] at this; cases this
      | cons y a => cases e; rw [after_cons]; exact g3 a b j rfl (Nat.lt_of_succ_lt_succ l)
theorem firstAt_none : ∀ {t prev}, firstAt prev t = none → ∀ a b j, t = a ++ b → ¬Match (after prev a) b j
  | [], _, _, a, b, j, e => by obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact no_empty
  | c :: r, prev, h, a, b, j, e => by
    unfold firstAt at h
    split at h
    · cases h
    · rename_i q
      cases a with
      | nil => cases e; intro m; have := match_iff.1 m; rw [show after prev [] = prev from rfl, q] at this; cases this
      | cons y a => cases e; rw [after_cons]; exact firstAt_none (Option.map_eq_none_iff.1 h) a b j rfl
theorem scanS_law : ∀ n prev t, t.length < n → Finds prev t (scanS n prev t).1 (scanS n prev t).2
  | 0, _, _, h => by omega
  | n + 1, prev, t, h => by
    unfold scanS
    cases q : firstAt prev t with
    | none => exact ⟨rfl, firstAt_none q⟩
    | some x =>
      obtain ⟨pre, k, post⟩ := x
      obtain ⟨g1, g2, g3⟩ := firstAt_some q
      refine ⟨g1, g2, g3, scanS_law n _ _ ?_⟩
      obtain ⟨u, _, ne⟩ := takes_front g2.2
      have := congrArg List.length g1; simp only [List.length_append] at this
      have : k.all.length ≠ 0 := fun z => ne (List.eq_nil_of_length_eq_zero z)
      omega
theorem finds_one : ∀ l l' prev t last last', Finds prev t l last → Finds prev t l' last' → l = l' ∧ last = last'
  | [], [], _, _, _, _, h, h' => ⟨rfl, h.1.trans h'.1.symm⟩
  | [], (pre, k, post) :: l', _, _, _, _, h, h' => absurd h'.2.1 (h.2 _ _ _ h'.1)
  | (pre, k, post) :: l, [], _, _, _, _, h, h' => absurd h.2.1 (h'.2 _ _ _ h.1)
  | (pre, k, post) :: l, (pre', k', post') :: l', prev, t, last, last', h, h' => by
    obtain ⟨e, m, f, g⟩ := h; obtain ⟨e', m', f', g'⟩ := h'
    have hl : pre.length = pre'.length := by
      rcases Nat.lt_trichotomy pre.length pre'.length with q | q | q
      · exact absurd m (f' _ _ _ e q)
      · exact q
      · exact absurd m' (f _ _ _ e' q)
    obtain ⟨rfl, e2⟩ := List.append_inj (e.symm.trans e') hl
    rw [← e2] at m'
    have hk : k = k' := Option.some.inj ((takes_iff.1 m.2).symm.trans (takes_iff.1 m'.2))
    subst hk
    have hp := List.append_cancel_left e2; subst hp
    obtain ⟨rfl, rfl⟩ := finds_one l l' _ _ _ _ g g'; exact ⟨rfl, rfl⟩
theorem finds_iff {prev t l last} : Finds prev t l last ↔ (l, last) = scanS (t.length + 1) prev t := by
  have law := scanS_law (t.length + 1) prev t (Nat.lt_succ_self _)
  constructor
  · intro h; obtain ⟨h1, h2⟩ := finds_one _ _ _ _ _ _ h law; exact Prod.ext h1 h2
  · intro h; rw [← h] at law; exact law

/-! ### markup -/
/-- As in pydoc, but for a name behind `self.`: in front of a ( it is looked up as every other one, and `self.` is left out. -/
def markS (escape funcs classes methods : V) (k : Tok) (post : T) : M T := match k with
  | .own n => if called post = true then told "self.namelink" [.str n, methods, funcs, classes] else return cs "self.<strong>" ++ (n ++ cs "</strong>")
  | k => markOne escape funcs classes methods k post
def MarkS (escape funcs classes methods : V) (k : Tok) (post : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop :=
  (∀ n, k = .own n → (post.head? = some 40 → Told "self.namelink" [.str n, methods, funcs, classes] w s y K) ∧ (¬post.head? = some 40 → K (cs "self.<strong>" ++ (n ++ cs "</strong>")) s)) ∧
  ((∀ n, k ≠ .own n) → MarkOne escape funcs classes methods k post w s y K)
theorem markS_iff {e f c m k p w s y} {K : T → S → Prop} {q : T → S → R V} (h : ∀ t s, K t s ↔ y = q t s) : MarkS e f c m k p w s y K ↔ y = Then (markS e f c m k p w s) q := by
  have cl : called p = true ↔ p.head? = some 40 := by unfold called; simp
  have o : ∀ k, (∀ n, k ≠ .own n) → markS e f c m k p = markOne e f c m k p := fun k h => by cases k <;> first | rfl | exact absurd rfl (h _)
  by_cases z : ∃ n, k = .own n
  · obtain ⟨n, rfl⟩ := z
    refine Iff.trans ⟨fun r => r.1 n rfl, fun r => ⟨fun _ e => (by cases e; exact r), fun g => absurd rfl (g n)⟩⟩ ?_
    unfold markS; simp only [ite_run, then_ite, pure_run, then_ok, cl]; exact if_iff (told_iff_ h) (h _ _)
  · have z : ∀ n, k ≠ .own n := fun n e => z ⟨n, e⟩
    rw [o k z]; exact Iff.trans ⟨fun r => r.2 z, fun r => ⟨fun n e => absurd e (z n), fun _ => r⟩⟩ (markOne_iff h)
def markAllS (escape funcs classes methods : V) (last : T) : List (T × Tok × T) → T → M V
  | [], a => do let e ← Pd.escapeBy escape last; return .str (a ++ e)
  | (pre, k, post) :: l, a => do
    let e ← Pd.escapeBy escape pre
    let m ← markS escape funcs classes methods k post
    markAllS escape funcs classes methods last l (a ++ (e ++ m))
def MarkAllS (escape funcs classes methods : V) (last : T) (w : World) (y : R V) : List (T × Tok × T) → T → S → Prop
  | [], a, s => Pd.EscapeBy escape last w s y fun e s => y = (.ok (.str (a ++ e)), s)
  | (pre, k, post) :: l, a, s => Pd.EscapeBy escape pre w s y fun e s => MarkS escape funcs classes methods k post w s y fun m s => MarkAllS escape funcs classes methods last w y l (a ++ (e ++ m)) s
theorem markAllS_iff {e f c m last w y} : ∀ l a s, MarkAllS e f c m last w y l a s ↔ y = markAllS e f c m last l a w s
  | [], a, s => by unfold MarkAllS markAllS; rw [bind_run]; exact Pd.escapeBy_iff fun _ _ => Iff.rfl
  | (pre, k, post) :: l, a, s => by unfold MarkAllS markAllS; simp only [bind_run]; exact Pd.escapeBy_iff fun _ _ => markS_iff fun _ _ => markAllS_iff l _ _
/-- Py_TYPE(v)->tp_name of an object is in the state, cut at 200 bytes in the text. -/
def objClass (v : V) (s : S) : T := match v with
  | .obj n => (match s.attrs (cs "type of " ++ Bd.num n) with | some (.str t) => (UnicodeObj.CodecsPy.cutUtf8 200 (t.map Char.ofNat)).map Char.toNat | _ => cs "object")
  | v => kindOf v
/-- An instance of a subclass of str: its text is in the state. -/
def subText (v : V) (s : S) : Bool := match v with | .obj n => (s.attrs (cs "text of " ++ Bd.num n)).isSome | _ => false
def stringLike : X := typeX (cs "cannot use a bytes pattern on a string-like object")
def noBuffer (c : T) : X := typeX (cs "expected string or bytes-like object, got '" ++ (c ++ cs "'"))
/-- The text that the pattern searches: bytes and every other value that is no text are a TypeError. An object is asked for its buffer (getstring, Modules/_sre/sre.c:502-537): with one it is as bytes are, and an error of this, whatever it is, becomes a TypeError with the name of its type. An instance of a subclass of str has the mark of a missing shape. -/
def searched (t : V) : M T := match textOf t with
  | some t => return t
  | none => if (rawOf t).isSome = true then raise (typeX (cs "cannot use a string pattern on a bytes-like object")) else if known t = true then raise (typeX (cs "expected string or bytes-like object, got '" ++ (kindOf t ++ cs "'"))) else fun w s => if subText t s = true then (.error badShape, s) else match w.ask "__buffer__" [t] s with
    | (.ok _, s) => (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)
    | (.error _, s) => (.error (noBuffer (objClass t s)), s)
def Searched (v : V) (w : World) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ t, textOf v = some t → K t) ∧ (textOf v = none → ((rawOf v).isSome = true → y = (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)) ∧
  (¬(rawOf v).isSome = true → (known v = true → y = (.error (typeX (cs "expected string or bytes-like object, got '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → (subText v s = true → y = (.error badShape, s)) ∧ (¬subText v s = true →
    (∀ b s', w.ask "__buffer__" [v] s = (.ok b, s') → y = (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s')) ∧ ∀ e s', w.ask "__buffer__" [v] s = (.error e, s') → y = (.error (noBuffer (objClass v s')), s')))))
theorem searched_iff {v w s y} {K : T → Prop} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Searched v w s y K ↔ y = Then (searched v w s) k := by
  refine (optR_iff (p := fun t => k t s) h (if_iff Iff.rfl (if_iff Iff.rfl (if_iff (c := subText v s = true) Iff.rfl (b := match w.ask "__buffer__" [v] s with
    | (.ok _, s) => (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)
    | (.error _, s) => (.error (noBuffer (objClass v s)), s)) ?_)))).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rcases w.ask "__buffer__" [v] s with ⟨e | b, s'⟩
    · exact ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩
    · exact ⟨fun q => q.1 b s' rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩
  · unfold searched; cases textOf v with
    | some t => rfl
    | none =>
      dsimp only; simp only [ite_run, then_ite]
      congr 2
      by_cases a : subText v s = true
      · simp only [a, if_true]; rfl
      · simp only [a, if_false, Bool.false_eq_true]; rcases w.ask "__buffer__" [v] s with ⟨e | b, s'⟩ <;> rfl
def markupDoc (t escape funcs classes methods : V) : M V := do
  let e ← (ifV escape (return escape) (return .none) : M V)
  let t ← searched t
  markAllS e funcs classes methods (scanS (t.length + 1) false t).2 (scanS (t.length + 1) false t).1 []
/-- An escape that is false counts as none was given, and then that of self is asked. The text in front of each find is escaped, also when it is empty, and so is the rest. -/
def MarkupDocAt (t escape funcs classes methods : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IfV escape w s z (fun s => z = (.ok escape, s)) fun s => z = (.ok .none, s)) y fun e s =>
  Searched t w s y fun t => ∀ l last, Finds false t l last → MarkAllS e funcs classes methods last w y l [] s
theorem markupDoc_iff {t e f c m w s y} : MarkupDocAt t e f c m w s y ↔ y = markupDoc t e f c m w s := by
  unfold markupDoc; simp only [bind_run]
  refine got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => searched_iff fun t => ?_
  rw [← markAllS_iff]
  exact ⟨fun h => h _ _ (finds_iff.2 rfl), fun h l last f => by have := finds_iff.1 f; rw [← show l = _ from congrArg Prod.fst this, ← show last = _ from congrArg Prod.snd this] at h; exact h⟩
def markupDocA (t : V) (escape funcs classes methods : Option V) : M V := markupDoc t (dflt escape .none) (dflt funcs noDict) (dflt classes noDict) (dflt methods noDict)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
