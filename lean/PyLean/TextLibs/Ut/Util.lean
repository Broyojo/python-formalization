import PyLean.TextLibs.Ut.Diffs
import PyLean.TextLibs.Ut.Warns
import PyLean.TextLibs.Ut.Run

/-! Lib/unittest/util.py, CPython 3.15.2, with its laws. A list is read by its members; an object that is known by identity only is asked for each item, comparison, truth and text. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _shorten (:17-21) -/
/-- Where a slice ends for the bound i, of n characters -/
def cutAt (n : Nat) (i : Int) : Nat := if i < 0 then ((n : Int) + i).toNat else min i.toNat n
def shorten (t : T) (p q : Int) : M T :=
  let skip : Int := t.length - p - q
  if 12 < skip then do let n ← numT skip; return t.take (cutAt t.length p) ++ (cs "[" ++ (n ++ (cs " chars]" ++ t.drop (cutAt t.length (t.length - q)))))
  else return t
/-- a is t[:i] and b is t[i:]: a bound below 0 counts from the end, and one beyond an end is this end. -/
def Cuts (t : T) (i : Int) (a b : T) : Prop := t = a ++ b ∧ (i < 0 → (b.length : Int) = min (-i) t.length) ∧ (¬i < 0 → (a.length : Int) = min i t.length)
theorem cuts_iff {t : T} {i a b} : Cuts t i a b ↔ a = t.take (cutAt t.length i) ∧ b = t.drop (cutAt t.length i) := by
  constructor
  · rintro ⟨rfl, h1, h2⟩
    have e : cutAt (a ++ b).length i = a.length := by
      unfold cutAt; rw [List.length_append] at h1 h2 ⊢
      split
      · next h => have := h1 h; omega
      · next h => have := h2 h; omega
    rw [e]; simp
  · rintro ⟨rfl, rfl⟩
    refine ⟨(List.take_append_drop _ _).symm, fun h => ?_, fun h => ?_⟩
    · rw [List.length_drop]; unfold cutAt; rw [if_pos h]; omega
    · rw [List.length_take]; unfold cutAt; rw [if_neg h]; omega
def Shorten {β : Type} (t : T) (p q : Int) (s : S) (y : R β) (K : T → Prop) : Prop :=
  (12 < (t.length : Int) - p - q → IsNumT (t.length - p - q) s y fun n => ∀ a b c d, Cuts t p a b → Cuts t (t.length - q) c d → K (a ++ (cs "[" ++ (n ++ (cs " chars]" ++ d))))) ∧ (¬12 < (t.length : Int) - p - q → K t)
theorem shorten_iff {β : Type} {t p q s w} {y : R β} {K} {k : T → S → R β} (h : ∀ v, K v ↔ y = k v s) : Shorten t p q s y K ↔ y = Then (shorten t p q w s) k := by
  unfold Shorten shorten; rw [ite_run, then_ite, bind_run, then_then]
  refine if_iff (isNumT_iff fun n => ?_) (h _)
  rw [pure_run, then_ok, ← h]
  exact ⟨fun l => l _ _ _ _ (cuts_iff.2 ⟨rfl, rfl⟩) (cuts_iff.2 ⟨rfl, rfl⟩), fun l a b c d h1 h2 => by rw [(cuts_iff.1 h1).1, (cuts_iff.1 h2).2]; exact l⟩
def shortenU (t : T) (p q : Int) : M V := do return .str (← shorten t p q)
def ShortenAt (t : T) (p q : Int) (_ : World) (s : S) (y : R V) : Prop := Shorten t p q s y fun t => y = (.ok (.str t), s)
theorem shortenU_iff {t p q w s y} : ShortenAt t p q w s y ↔ y = shortenU t p q w s := by unfold shortenU; rw [bind_run]; exact shorten_iff fun _ => Iff.rfl

/-! ### _common_prefix (:23-31) -/
/-- min and max of texts: the first of those that are least, or greatest -/
def minT : T → List T → T | a, [] => a | a, x :: l => minT (if x < a then x else a) l
def maxT : T → List T → T | a, [] => a | a, x :: l => maxT (if a < x then x else a) l
def rangeS : X := builtinX "IndexError" ["LookupError"] (cs "string index out of range")
/-- `for i, c in enumerate(s1): if c != s2[i]: return s1[:i]`, from i on -/
def prefixFrom (a b : T) : Nat → T → M T
  | _, [] => return a
  | i, c :: r => match b[i]? with | none => raise rangeS | some d => if c ≠ d then return a.take i else prefixFrom a b (i + 1) r
def commonPrefix : List T → M T | [] => return [] | x :: l => prefixFrom (minT x l) (maxT x l) 0 (minT x l)
/-- r begins each text of l, and all else that does so begins r; no text has nothing in common. -/
def Longest (l : List T) (r : T) : Prop := (l = [] → r = []) ∧ (l ≠ [] → (∀ t ∈ l, r <+: t) ∧ ∀ p, (∀ t ∈ l, p <+: t) → p <+: r)
theorem longest_one {l r r'} (h : Longest l r) (h' : Longest l r') : r = r' := by
  by_cases e : l = []
  · rw [h.1 e, h'.1 e]
  · have a := (h'.2 e).2 _ (h.2 e).1; have b := (h.2 e).2 _ (h'.2 e).1
    exact a.eq_of_length (Nat.le_antisymm a.length_le b.length_le)
def lcp : T → T → T | c :: a, d :: b => if c = d then c :: lcp a b else [] | _, _ => []
theorem lcp_iff : ∀ {a b p : T}, p <+: lcp a b ↔ p <+: a ∧ p <+: b
  | [], b, p => by unfold lcp; exact ⟨fun h => by rw [List.prefix_nil.1 h]; exact ⟨List.nil_prefix, List.nil_prefix⟩, fun h => h.1⟩
  | c :: a, [], p => by unfold lcp; exact ⟨fun h => by rw [List.prefix_nil.1 h]; exact ⟨List.nil_prefix, List.nil_prefix⟩, fun h => h.2⟩
  | c :: a, d :: b, p => by
    unfold lcp
    cases p with
    | nil => simp
    | cons x p =>
      split
      · next e => subst e; rw [List.cons_prefix_cons, List.cons_prefix_cons, List.cons_prefix_cons, lcp_iff]; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
      · next e => rw [List.prefix_nil, List.cons_prefix_cons, List.cons_prefix_cons]; exact ⟨fun h => (by cases h), fun h => absurd (h.1.1.symm.trans h.2.1) e⟩
theorem prefixFrom_run {a b : T} (w s) : ∀ {pre r q : T}, a = pre ++ r → b = pre ++ q → ¬q < r → prefixFrom a b pre.length r w s = (.ok (pre ++ lcp r q), s)
  | pre, [], q, h1, h2, _ => by unfold prefixFrom lcp; rw [h1]; rfl
  | pre, c :: r, [], _, _, h => absurd (List.nil_lt_cons c r) h
  | pre, c :: r, d :: q, h1, h2, h => by
    unfold prefixFrom lcp
    have e : b[pre.length]? = some d := by rw [h2]; simp
    rw [e]; dsimp only
    by_cases q1 : c = d
    · subst q1
      rw [if_neg (fun k => k rfl), if_pos rfl]
      have := prefixFrom_run (a := a) (b := b) w s (pre := pre ++ [c]) (r := r) (q := q) (by rw [h1]; simp) (by rw [h2]; simp) (fun k => h (List.cons_lt_cons_iff.2 (.inr ⟨rfl, k⟩)))
      rw [List.length_append] at this; exact this.trans (by simp)
    · rw [if_pos q1, if_neg q1, h1]; simp [pure_run]
/-- What begins the least and the greatest begins all between them. -/
theorem prefix_between : ∀ {p a x b : T}, p <+: a → p <+: b → ¬x < a → ¬b < x → p <+: x
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | c :: p, a, x, b, h1, h2, h3, h4 => by
    obtain ⟨a', rfl⟩ := h1; obtain ⟨b', rfl⟩ := h2
    cases x with
    | nil => exact absurd (List.nil_lt_cons _ _) h3
    | cons d x =>
      simp only [List.cons_append, List.cons_lt_cons_iff, not_or, not_and] at h3 h4
      have e : c = d := Nat.le_antisymm (Nat.le_of_not_lt h3.1) (Nat.le_of_not_lt h4.1)
      subst e
      exact List.cons_prefix_cons.2 ⟨rfl, prefix_between (List.prefix_append _ _) (List.prefix_append _ _) (h3.2 rfl) (h4.2 rfl)⟩
theorem tlt {a b c : T} (h : a < b) (k : b < c) : a < c := List.lt_trans h k
theorem tle1 {a b c : T} (h : ¬b < a) (k : b < c) : a < c := List.lt_of_le_of_lt (List.not_lt.1 h) k
theorem tle2 {a b c : T} (k : a < b) (h : ¬c < b) : a < c := by
  by_cases q : a < c
  · exact q
  · exact absurd (tle1 q k) h
theorem minT_spec : ∀ {l : List T} {a}, minT a l ∈ a :: l ∧ ∀ t ∈ a :: l, ¬t < minT a l
  | [], a => ⟨by simp [minT], by simp [minT]⟩
  | x :: l, a => by
    unfold minT; have ih := minT_spec (l := l) (a := if x < a then x else a)
    refine ⟨?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 ih.1 with q | q
      · rw [q]; split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)
    · have hm := ih.2 _ (List.mem_cons_self ..)
      rcases List.mem_cons.1 ht with rfl | ht
      · split at hm
        · next h => rw [if_pos h]; exact fun k => hm (tlt h k)
        · next h => rw [if_neg h]; exact hm
      · rcases List.mem_cons.1 ht with rfl | ht
        · split at hm
          · next h => rw [if_pos h]; exact hm
          · next h => rw [if_neg h]; exact fun k => hm (tle1 h k)
        · exact ih.2 _ (List.mem_cons_of_mem _ ht)
theorem maxT_spec : ∀ {l : List T} {a}, maxT a l ∈ a :: l ∧ ∀ t ∈ a :: l, ¬maxT a l < t
  | [], a => ⟨by simp [maxT], by simp [maxT]⟩
  | x :: l, a => by
    unfold maxT; have ih := maxT_spec (l := l) (a := if a < x then x else a)
    refine ⟨?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 ih.1 with q | q
      · rw [q]; split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)
    · have hm := ih.2 _ (List.mem_cons_self ..)
      rcases List.mem_cons.1 ht with rfl | ht
      · split at hm
        · next h => rw [if_pos h]; exact fun k => hm (tlt k h)
        · next h => rw [if_neg h]; exact hm
      · rcases List.mem_cons.1 ht with rfl | ht
        · split at hm
          · next h => rw [if_pos h]; exact hm
          · next h => rw [if_neg h]; exact fun k => hm (tle2 k h)
        · exact ih.2 _ (List.mem_cons_of_mem _ ht)
/-- There is always one, and it is what the function gives: s2[i] is never out of range. -/
theorem commonPrefix_run (l : List T) (w : World) (s : S) : ∃ r, commonPrefix l w s = (.ok r, s) ∧ Longest l r := by
  cases l with
  | nil => exact ⟨[], rfl, fun _ => rfl, fun h => absurd rfl h⟩
  | cons x l =>
    have h1 := minT_spec (l := l) (a := x); have h2 := maxT_spec (l := l) (a := x)
    refine ⟨lcp (minT x l) (maxT x l), prefixFrom_run w s (pre := []) rfl rfl (h1.2 _ h2.1), fun h => (by cases h), fun _ => ⟨fun t ht => ?_, fun p hp => lcp_iff.2 ⟨hp _ h1.1, hp _ h2.1⟩⟩⟩
    have := lcp_iff.1 (List.prefix_refl (lcp (minT x l) (maxT x l)))
    exact prefix_between this.1 this.2 (h1.2 t ht) (h2.2 t ht)
theorem longest_iff {β : Type} {l s w} {y : R β} {K : T → Prop} {k : T → S → R β} (h : ∀ v, K v ↔ y = k v s) : (∀ r, Longest l r → K r) ↔ y = Then (commonPrefix l w s) k := by
  obtain ⟨r, h1, h2⟩ := commonPrefix_run l w s
  rw [h1, then_ok, ← h]; exact ⟨fun l => l r h2, fun l r' h' => longest_one h2 h' ▸ l⟩
def commonPrefixU (l : List T) : M V := do return .str (← commonPrefix l)
def CommonPrefixAt (l : List T) (_ : World) (s : S) (y : R V) : Prop := ∀ r, Longest l r → y = (.ok (.str r), s)
theorem commonPrefixU_iff {l w s y} : CommonPrefixAt l w s y ↔ y = commonPrefixU l w s := by unfold commonPrefixU; rw [bind_run]; exact longest_iff fun _ => Iff.rfl

/-! ### safe_repr, strclass (:54-64) -/
def reprOr (v : V) : M T := tryX (reprM v) ["Exception"] fun _ => do text (← call "object.__repr__" [v])
def safeRepr (v short : V) : M T := do
  let t ← reprOr v
  if (← truthM short) = false then return t else if t.length < 80 then return t else return t.take 80 ++ cs " [truncated]..."
/-- `repr(v)`, for any Exception what object.__repr__ gives -/
def ReprOr {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ∀ x, Repr v w s x (fun t s => x = (.ok t, s)) → Or x ["Exception"] y (fun _ s => On (w.ask "object.__repr__" [v] s) y fun r s => IsText r s y fun t => K t s) K
theorem reprOr_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : ReprOr v w s y K ↔ y = Then (reprOr v w s) k := by
  unfold ReprOr reprOr; rw [try_run, then_else]
  refine (one_iff (c := reprM v w s) fun x => ?_).trans (or_iff (fun _ _ => ?_) h)
  · rw [repr_iff fun _ _ => Iff.rfl, then_pure]
  · rw [bind_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
def SafeRepr {β : Type} (v short : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReprOr v w s y fun t s => Truth short w s y fun b s =>
  (b = false → K t s) ∧ (¬b = false → (t.length < 80 → K t s) ∧ (¬t.length < 80 → ∀ a b, t = a ++ b → a.length = 80 → K (a ++ cs " [truncated]...") s))
theorem front_iff {n : Nat} {t : T} {P : T → Prop} (h : n ≤ t.length) : (∀ a b, t = a ++ b → a.length = n → P a) ↔ P (t.take n) :=
  ⟨fun l => l _ _ (List.take_append_drop n t).symm (by rw [List.length_take]; omega), fun l a b e q => by rw [e, ← q, List.take_left] at l; exact l⟩
theorem safeRepr_iff {β : Type} {v o w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : SafeRepr v o w s y K ↔ y = Then (safeRepr v o w s) k := by
  unfold SafeRepr safeRepr; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact reprOr_iff fun t s => truth_iff fun b s => if_iff (h _ _) (if_iff2 (fun _ => h _ _) fun q => (front_iff (P := fun a => K (a ++ cs " [truncated]...") s) (Nat.le_of_not_lt q)).trans (h _ _))
def safeReprU (v short : V) : M V := do return .str (← safeRepr v short)
def safeReprA (v : V) (short : Option V) : M V := safeReprU v (dflt short (.bool false))
def SafeReprAt (v short : V) (w : World) (s : S) (y : R V) : Prop := SafeRepr v short w s y fun t s => y = (.ok (.str t), s)
theorem safeReprU_iff {v o w s y} : SafeReprAt v o w s y ↔ y = safeReprU v o w s := by unfold safeReprU; rw [bind_run]; exact safeRepr_iff fun _ _ => Iff.rfl
/-- `"%s.%s" % (cls.__module__, cls.__qualname__)` is compiled like an f-string: each text is made before the next attribute is read. -/
def strclassU (c : V) : M V := do
  let m ← strM (← readP c "__module__")
  let q ← strM (← readP c "__qualname__")
  return .str (m ++ (cs "." ++ q))
def StrclassAt (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__module__" w s y fun m s => Str m w s y fun m s => ReadP c "__qualname__" w s y fun q s => Str q w s y fun q s => y = (.ok (.str (m ++ (cs "." ++ q))), s)
theorem strclass_iff {c w s y} : StrclassAt c w s y ↔ y = strclassU c w s := by unfold StrclassAt strclassU; ut

/-! ### _common_shorten_repr (:33-52) -/
/-- `tuple(map(safe_repr, args))`: a StopIteration of safe_repr ends it. -/
def reprAll : List V → M (List T)
  | [] => return []
  | v :: l => do match ← tryE (safeRepr v (.bool false)) ["StopIteration"] with | .inl _ => return [] | .inr t => return t :: (← reprAll l)
def ReprAll {β : Type} (w : World) (y : R β) : List V → (List T → S → Prop) → S → Prop
  | [], K, s => K [] s
  | v :: l, K, s => ∀ x, SafeRepr v (.bool false) w s x (fun t s => x = (.ok t, s)) → Or x ["StopIteration"] y (fun _ s => K [] s) fun t s => ReprAll w y l (fun r s => K (t :: r) s) s
theorem reprAll_iff {β : Type} {w} {y : R β} : ∀ {l K} {k : List T → S → R β} {s}, (∀ v s, K v s ↔ y = k v s) → (ReprAll w y l K s ↔ y = Then (reprAll l w s) k)
  | [], _, _, _, h => h _ _
  | v :: l, K, k, s, h => by
    unfold ReprAll reprAll; rw [bind_run, then_then, tryE_run]
    refine (one_iff (c := safeRepr v (.bool false) w s) fun x => ?_).trans (or_iff (fun _ _ => h _ _) fun _ _ => ?_)
    · rw [safeRepr_iff fun _ _ => Iff.rfl, then_pure]
    · dsimp only; rw [bind_run, then_then]; exact reprAll_iff fun _ _ => h _ _
def shortenAll (n : Nat) (p : T) : List T → M (List T) | [] => return [] | t :: l => do let r ← shorten (t.drop n) 41 5; return (p ++ r) :: (← shortenAll n p l)
/-- The texts of l without their first n characters are shortened to 41 and 5, and get p in front. -/
def ShortenAll {β : Type} (n : Nat) (p : T) (y : R β) (s : S) : List T → (List T → Prop) → Prop
  | [], K => K []
  | t :: l, K => ∀ a b, t = a ++ b → a.length = n → Shorten b 41 5 s y fun r => ShortenAll n p y s l fun l => K ((p ++ r) :: l)
theorem back_iff {n : Nat} {t : T} {P : T → Prop} (h : n ≤ t.length) : (∀ a b, t = a ++ b → a.length = n → P b) ↔ P (t.drop n) :=
  ⟨fun l => l _ _ (List.take_append_drop n t).symm (by rw [List.length_take]; omega), fun l a b e q => by rw [e, ← q, List.drop_left] at l; exact l⟩
theorem shortenAll_iff {β : Type} {n p s w} {y : R β} : ∀ {l : List T} {K} {k : List T → S → R β}, (∀ t ∈ l, n ≤ t.length) → (∀ v, K v ↔ y = k v s) → (ShortenAll n p y s l K ↔ y = Then (shortenAll n p l w s) k)
  | [], _, _, _, h => h _
  | t :: l, K, k, g, h => by
    unfold ShortenAll shortenAll; rw [bind_run, then_then]
    refine (back_iff (P := fun b => Shorten b 41 5 s y fun r => ShortenAll n p y s l fun l => K ((p ++ r) :: l)) (g t (by simp))).trans (shorten_iff fun r => ?_)
    rw [bind_run, then_then]; exact shortenAll_iff (fun t h => g t (by simp [h])) fun _ => h _
def longest : List T → Nat | [] => 0 | t :: l => max t.length (longest l)
def assertX : X := builtinX "AssertionError" []
def texts (l : List T) : V := V.list (l.map .str)
def commonShorten (args : List V) : M V := do
  let l ← reprAll args
  if l = [] then raise (valueX (cs "max() iterable argument is empty"))
  else if longest l ≤ 80 then return texts l
  else do
    let p ← commonPrefix l
    let common : Int := 80 - ((longest l : Int) - p.length + 5 + 12)
    if 5 < common then do
      if 5 + 12 + 5 + ((longest l : Int) - p.length) < 80 then do let q ← shorten p 5 common; return texts (l.map fun t => q ++ t.drop p.length)
      else raise assertX
    else do let q ← shorten p 5 5; return texts (← shortenAll p.length q l)
/-- n is the length of the longest text of l. -/
def IsMax (l : List T) (n : Nat) : Prop := (∃ t ∈ l, t.length = n) ∧ ∀ t ∈ l, t.length ≤ n
theorem longest_max : ∀ {l : List T}, l ≠ [] → IsMax l (longest l)
  | [], h => absurd rfl h
  | [t], _ => ⟨⟨t, by simp, by simp [longest]⟩, by simp [longest]⟩
  | t :: u :: l, _ => by
    obtain ⟨⟨z, hz, e⟩, g⟩ := longest_max (l := u :: l) (by simp)
    show IsMax _ (max t.length (longest (u :: l)))
    refine ⟨?_, fun x hx => ?_⟩
    · by_cases q : t.length ≤ longest (u :: l)
      · exact ⟨z, List.mem_cons_of_mem _ hz, by omega⟩
      · exact ⟨t, by simp, by omega⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := g x hx; omega
theorem max_iff {l : List T} {P : Nat → Prop} (h : l ≠ []) : (∀ n, IsMax l n → P n) ↔ P (longest l) := by
  refine ⟨fun k => k _ (longest_max h), fun k n hn => ?_⟩
  obtain ⟨⟨a, ha, ea⟩, ga⟩ := longest_max h; obtain ⟨⟨b, hb, eb⟩, gb⟩ := hn
  have h1 := ga b hb; have h2 := gb a ha
  have e : n = longest l := by omega
  rw [e]; exact k
/-- The safe_repr of each argument. When none is longer than 80 characters, they are the answer. Else m is the longest length and p the longest text that begins all of them. If the rest of the longest has less than 58 characters, p alone is shortened, so that all fits into 80; else p to 5 and 5 characters, and each rest to 41 and 5. -/
def CommonShortenAt (args : List V) (w : World) (s : S) (y : R V) : Prop := ReprAll w y args (fun l s =>
  (l = [] → y = (.error (valueX (cs "max() iterable argument is empty")), s)) ∧ (¬l = [] → ∀ m, IsMax l m → (m ≤ 80 → y = (.ok (texts l), s)) ∧ (¬m ≤ 80 → ∀ p, Longest l p →
    ((m : Int) - p.length < 58 → Shorten p 5 (63 - ((m : Int) - p.length)) s y fun q => ∀ r : List T, l = r.map (p ++ ·) → y = (.ok (texts (r.map (q ++ ·))), s)) ∧
    (¬(m : Int) - p.length < 58 → Shorten p 5 5 s y fun q => ShortenAll p.length q y s l fun r => y = (.ok (texts r), s))))) s
theorem rests {p : T} : ∀ {l : List T}, (∀ t ∈ l, p <+: t) → l = (l.map (·.drop p.length)).map (p ++ ·)
  | [], _ => rfl
  | t :: l, h => by
    obtain ⟨u, rfl⟩ := h _ (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, ← rests fun t ht => h t (by simp [ht])]; simp
theorem commonShorten_iff {a w s y} : CommonShortenAt a w s y ↔ y = commonShorten a w s := by
  unfold CommonShortenAt commonShorten; rw [bind_run]
  refine reprAll_iff fun l s => ?_
  rw [ite_run]; refine if_iff2 (fun _ => Iff.rfl) fun hl => ?_
  rw [max_iff (P := fun m => (m ≤ 80 → y = (.ok (texts l), s)) ∧ (¬m ≤ 80 → ∀ p, Longest l p → _ )) hl, ite_run]
  refine if_iff Iff.rfl ?_
  rw [bind_run]
  obtain ⟨p, h1, h2⟩ := commonPrefix_run l w s
  have pre := (h2.2 hl).1
  rw [h1, then_ok]
  have one : ∀ {P : T → Prop}, (∀ p, Longest l p → P p) ↔ P p := ⟨fun k => k p h2, fun k q hq => longest_one h2 hq ▸ k⟩
  rw [one, ite_run]
  have c1 : (5 : Int) < 80 - ((longest l : Int) - p.length + 5 + 12) ↔ (longest l : Int) - p.length < 58 := by omega
  simp only [c1]
  refine if_iff2 (fun q => ?_) fun _ => ?_
  · rw [ite_run, if_pos (by omega), bind_run]
    have e : (80 : Int) - ((longest l : Int) - p.length + 5 + 12) = 63 - ((longest l : Int) - p.length) := by omega
    rw [e]
    refine shorten_iff fun q => ?_
    rw [pure_run]
    constructor
    · intro k; have := k _ (rests pre); rw [this, List.map_map]; rfl
    · rintro rfl r hr
      subst hr; rw [List.map_map]; simp [Function.comp_def]
  · rw [bind_run]; refine shorten_iff fun q => ?_
    rw [bind_run]; exact shortenAll_iff (fun t ht => (pre t ht).length_le) fun _ => Iff.rfl

/-! ### three_way_cmp (:132-134) -/
def threeWay (x z : V) : M V := do let a ← cmpM ">" x z; let b ← cmpM "<" x z; minusM a b
def ThreeWayAt (x z : V) (w : World) (s : S) (y : R V) : Prop := Cmp ">" x z w s y fun a s => Cmp "<" x z w s y fun b s => Minus a b w s y fun r s => y = (.ok r, s)
theorem threeWay_iff {a b w s y} : ThreeWayAt a b w s y ↔ y = threeWay a b w s := by
  unfold ThreeWayAt threeWay; rw [bind_run]; refine cmp_iff fun _ _ => ?_; rw [bind_run]; refine cmp_iff fun _ _ => ?_; rw [minus_iff fun _ _ => Iff.rfl, then_pure]
end PyLean.TextLibs.Pdb.Out.Dt.Ut
