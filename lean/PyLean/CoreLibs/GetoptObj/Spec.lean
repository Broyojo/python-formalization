import PyLean.CoreLibs.GetoptObj.Model

/-! What each function of Lib/getopt.py gives, as relations between the arguments and the result, each with a proof that the mirror is the
only function that satisfies it. -/

namespace PyLean.CoreLibs.GetoptObj

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (HasArg shortHasArg beforeEq)

/-- The option letter `c` is declared in `shorts` with the kind `k`: at its first place, no colon, one, or two or more follow. A colon is
never a letter. -/
def Kind (shorts : PStr) (c : Nat) (k : HasArg) : Prop :=
  c ≠ 58 ∧ ∃ pre post, shorts = pre ++ c :: post ∧ c ∉ pre ∧
    match k with
    | .no => post.head? ≠ some 58
    | .yes => post.head? = some 58 ∧ (post.drop 1).head? ≠ some 58
    | .maybe => ∃ more, post = 58 :: 58 :: more

/-- `short_has_arg(c, shorts)`. -/
def ShortHasIs (c : Nat) (shorts : PStr) (r : Except Err HasArg) : Prop :=
  (∀ k, Kind shorts c k → r = .ok k) ∧
  (c = 58 ∨ c ∉ shorts → r = .error (.getopt (cs "option -" ++ [c] ++ cs " not recognized") [c]))

def colons : PStr → HasArg
  | a :: b :: _ => if a = 58 then if b = 58 then .maybe else .yes else .no
  | [a] => if a = 58 then .yes else .no
  | [] => .no

theorem colons_iff (l : PStr) (k : HasArg) : (match k with
    | .no => l.head? ≠ some 58
    | .yes => l.head? = some 58 ∧ (l.drop 1).head? ≠ some 58
    | .maybe => ∃ more, l = 58 :: 58 :: more) ↔ colons l = k := by
  match l with
  | [] => cases k <;> simp [colons]
  | [a] => by_cases h : a = 58 <;> cases k <;> simp [colons, h]
  | a :: b :: l => by_cases h : a = 58 <;> by_cases h' : b = 58 <;> cases k <;> simp [colons, h, h']

theorem shortHasArg_cons (c d : Nat) (l : PStr) : shortHasArg c (d :: l) = if c = d ∧ d ≠ 58 then some (colons l) else shortHasArg c l := by
  conv => lhs; unfold shortHasArg
  congr 2
  match l with
  | [] => rfl
  | [a] =>
    by_cases h : a = 58
    · subst h; rfl
    · simp [colons, h]
  | a :: b :: l =>
    by_cases h : a = 58
    · subst h
      by_cases h' : b = 58
      · subst h'; rfl
      · simp [colons, h']
    · simp [colons, h]

theorem kind_iff (c : Nat) (k : HasArg) : ∀ shorts, Kind shorts c k ↔ shortHasArg c shorts = some k
  | [] => by simp [Kind, shortHasArg]
  | d :: l => by
    rw [shortHasArg_cons]
    by_cases h : c = d ∧ d ≠ 58
    · rw [ite_eq_left h, Option.some.injEq, ← colons_iff]
      obtain ⟨rfl, h58⟩ := h
      constructor
      · rintro ⟨_, pre, post, he, hn, hk⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq, true_and] at he; exact he ▸ hk
        | cons e pre => simp only [List.cons_append, List.cons.injEq] at he; exact absurd he.1 (fun h => hn (by simp [h]))
      · exact fun hk => ⟨h58, [], l, rfl, by simp, hk⟩
    · rw [ite_eq_right h, ← kind_iff c k l]
      constructor
      · rintro ⟨h58, pre, post, he, hn, hk⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; exact absurd ⟨he.1.symm, he.1 ▸ h58⟩ h
        | cons e pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact ⟨h58, pre, post, he.2, fun h => hn (by simp [h]), hk⟩
      · rintro ⟨h58, pre, post, he, hn, hk⟩
        refine ⟨h58, d :: pre, post, by rw [he]; rfl, ?_, hk⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun hc => h ⟨hc, hc ▸ h58⟩, hn⟩

theorem unknown_iff (c : Nat) : ∀ shorts, c = 58 ∨ c ∉ shorts ↔ shortHasArg c shorts = none
  | [] => by simp [shortHasArg]
  | d :: l => by
    rw [shortHasArg_cons]
    by_cases h : c = d ∧ d ≠ 58
    · obtain ⟨rfl, h⟩ := h; simp [h]
    · rw [ite_eq_right h, ← unknown_iff c l]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro (h' | h')
        · exact .inl h'
        · exact .inr h'.2
      · rintro (h' | h')
        · exact .inl h'
        · by_cases hc : c = 58
          · exact .inl hc
          · exact .inr ⟨fun e => h ⟨e, e ▸ hc⟩, h'⟩

theorem shortHas_iff (c : Nat) (shorts : PStr) (r : Except Err HasArg) : ShortHasIs c shorts r ↔ r = shortHas c shorts := by
  unfold ShortHasIs shortHas
  simp only [kind_iff, unknown_iff]
  cases h : shortHasArg c shorts <;> simp [notRecognized1]

section
variable {ω : Type} (B : Behave ω)

/-- The strings of `longopts`, and those that begin with `opt`. -/
def strs (l : List (Item ω)) : List PStr := l.filterMap fun | .str s => some s | .obj _ => none
def fits (opt : PStr) (l : List (Item ω)) : List PStr := (strs l).filter fun s => opt.isPrefixOf s

/-- The first item of `l` that is no string and raises, raises `e`. -/
def FirstBad (l : List (Item ω)) (e : PyExc) : Prop :=
  ∃ pre w post, l = pre ++ .obj w :: post ∧ B.starts w = some e ∧ ∀ v, .obj v ∈ pre → B.starts v = none

/-- `long_has_args(opt, longs)`: whether the option takes an argument, and its full name. -/
def LongHasIs (opt : PStr) (longs : List (Item ω)) (r : Except Err (HasArg × PStr)) : Prop :=
  (∀ e, FirstBad B longs e → r = .error (.py e)) ∧
  ((∀ w, .obj w ∈ longs → B.starts w = none) →
    (opt ∈ strs longs → r = .ok (.no, opt)) ∧
    (opt ∉ strs longs → opt ++ cs "=" ∈ strs longs → r = .ok (.yes, opt)) ∧
    (opt ∉ strs longs → opt ++ cs "=" ∉ strs longs → opt ++ cs "=?" ∈ strs longs → r = .ok (.maybe, opt)) ∧
    (opt ∉ strs longs → opt ++ cs "=" ∉ strs longs → opt ++ cs "=?" ∉ strs longs →
      (fits opt longs = [] → r = .error (.getopt (cs "option --" ++ opt ++ cs " not recognized") opt)) ∧
      (∀ n, fits opt longs = [n ++ cs "=?"] → r = .ok (.maybe, n)) ∧
      (∀ n, fits opt longs = [n ++ cs "="] → r = .ok (.yes, n)) ∧
      (∀ n, fits opt longs = [n] → ¬ cs "=" <:+ n → ¬ cs "=?" <:+ n → r = .ok (.no, n)) ∧
      (2 ≤ (fits opt longs).length → r = .error (.getopt
        (cs "option --" ++ opt ++ cs " not a unique prefix; possible options: " ++ joinComma (fits opt longs)) opt))))

theorem possible_bad (opt : PStr) : ∀ (l : List (Item ω)) (e : PyExc), FirstBad B l e → possible B opt l = .error (.py e)
  | l, e, ⟨pre, w, post, he, hw, hp⟩ => by
    subst he
    induction pre with
    | nil => simp [possible, hw]
    | cons a pre ih =>
      have ih := ih fun v hv => hp v (by simp [hv])
      cases a with
      | str s => simp [possible, ih]
      | obj v => simp [possible, hp v (by simp), ih]

theorem take_prefix (opt o : PStr) : o.take opt.length = opt ↔ opt.isPrefixOf o = true := by
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]; exact eq_comm

theorem possible_ok (opt : PStr) : ∀ (l : List (Item ω)), (∀ w, .obj w ∈ l → B.starts w = none) → possible B opt l = .ok (fits opt l)
  | [], _ => rfl
  | .str o :: l, h => by
    rw [possible, possible_ok opt l fun w hw => h w (by simp [hw])]
    simp only [take_prefix, fits, strs, List.filterMap_cons, List.filter_cons]
  | .obj w :: l, h => by
    rw [possible, h w (by simp), possible_ok opt l fun w hw => h w (by simp [hw])]; rfl

theorem bad_or (l : List (Item ω)) : (∃ e, FirstBad B l e) ∨ ∀ w, .obj w ∈ l → B.starts w = none := by
  induction l with
  | nil => exact .inr (by simp)
  | cons a l ih =>
    have more : (∀ v, a = .obj v → B.starts v = none) → (∃ e, FirstBad B (a :: l) e) ∨ ∀ w, .obj w ∈ a :: l → B.starts w = none := by
      intro ha
      rcases ih with ⟨e, pre, w, post, he, hw, hp⟩ | h
      · refine .inl ⟨e, a :: pre, w, post, by rw [he]; rfl, hw, fun v hv => ?_⟩
        rcases List.mem_cons.1 hv with h | h
        · exact ha v h.symm
        · exact hp v h
      · refine .inr fun v hv => ?_
        rcases List.mem_cons.1 hv with h' | h'
        · exact ha v h'.symm
        · exact h v h'
    cases a with
    | str s => exact more (by simp)
    | obj w =>
      cases hw : B.starts w with
      | some e => exact .inl ⟨e, [], w, l, rfl, hw, by simp⟩
      | none => exact more fun v hv => by cases hv; exact hw

theorem mem_fits (opt : PStr) (l : List (Item ω)) (t : PStr) : opt ++ t ∈ fits opt l ↔ opt ++ t ∈ strs l := by
  simp [fits, List.mem_filter, List.isPrefixOf_iff_prefix]
theorem mem_fits' (opt : PStr) (l : List (Item ω)) : opt ∈ fits opt l ↔ opt ∈ strs l := by
  have := mem_fits opt l []; simpa using this

theorem endsWith_iff (s t : PStr) : endsWith s t = true ↔ t <:+ s := by
  rw [endsWith, decide_eq_true_eq, List.suffix_iff_eq_drop]; exact eq_comm

theorem longHas_is (opt : PStr) (longs : List (Item ω)) : LongHasIs B opt longs (longHas B opt longs) := by
  refine ⟨fun e h => by rw [longHas, possible_bad B opt _ _ h], fun h => ?_⟩
  rw [longHas, possible_ok B opt _ h]
  have ne : ∀ t, opt ++ t ∈ strs longs → fits opt longs ≠ [] := fun t ht h0 => by
    have := (mem_fits opt longs t).2 ht; rw [h0] at this; simp at this
  have e1 : cs "=" = [61] := by decide
  have e2 : cs "=?" = [61, 63] := by decide
  simp only [e1, e2, mem_fits, mem_fits']
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ⟨fun h0 => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn s1 s2 => ?_, fun h4 => ?_⟩⟩
  · rw [ite_eq_right (ne [] (by simpa using h1)), ite_eq_left h1]
  · rw [ite_eq_right (ne _ h2), ite_eq_right h1, ite_eq_left h2]
  · rw [ite_eq_right (ne _ h3), ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · rw [ite_eq_left h0]; rfl
  · rw [hn, ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    dsimp only
    rw [ite_eq_left ((endsWith_iff _ _).2 (List.suffix_append _ _))]; simp
  · rw [hn, ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    dsimp only
    have : ¬ endsWith (n ++ [61]) [61, 63] = true := by
      rw [endsWith_iff]
      rintro ⟨t, ht⟩
      have := congrArg List.getLast? ht
      simp at this
    rw [ite_eq_right this, ite_eq_left ((endsWith_iff _ _).2 (List.suffix_append _ _))]; simp
  · rw [hn, ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    dsimp only
    rw [ite_eq_right (by rw [endsWith_iff]; exact s2), ite_eq_right (by rw [endsWith_iff]; exact s1)]
  · rw [ite_eq_right (by intro h0; rw [h0] at h4; simp at h4), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    split
    · rename_i hm; rw [hm] at h4; simp at h4
    · rfl

theorem longHas_iff (opt : PStr) (longs : List (Item ω)) (r : Except Err (HasArg × PStr)) : LongHasIs B opt longs r ↔ r = longHas B opt longs := by
  constructor
  · intro hr
    have hm := longHas_is B opt longs
    rcases bad_or B longs with ⟨e, he⟩ | h
    · rw [hr.1 e he, hm.1 e he]
    obtain ⟨a1, a2, a3, a4⟩ := hr.2 h
    obtain ⟨b1, b2, b3, b4⟩ := hm.2 h
    by_cases h1 : opt ∈ strs longs
    · rw [a1 h1, b1 h1]
    by_cases h2 : opt ++ cs "=" ∈ strs longs
    · rw [a2 h1 h2, b2 h1 h2]
    by_cases h3 : opt ++ cs "=?" ∈ strs longs
    · rw [a3 h1 h2 h3, b3 h1 h2 h3]
    obtain ⟨a4, a5, a6, a7, a8⟩ := a4 h1 h2 h3
    obtain ⟨b4, b5, b6, b7, b8⟩ := b4 h1 h2 h3
    match hf : fits opt longs with
    | [] => rw [a4 hf, b4 hf]
    | [m] =>
      by_cases s1 : cs "=?" <:+ m
      · obtain ⟨n, rfl⟩ := s1; rw [a5 n hf, b5 n hf]
      by_cases s2 : cs "=" <:+ m
      · obtain ⟨n, rfl⟩ := s2; rw [a6 n hf, b6 n hf]
      rw [a7 m hf s2 s1, b7 m hf s2 s1]
    | a :: b :: l => rw [a8 (by simp [hf]), b8 (by simp [hf])]
  · rintro rfl; exact longHas_is B opt longs

/-- `optarg or ''`. -/
inductive Or : Item ω → Except Err (Item ω) → Prop
  | str (s) : Or (.str s) (.ok (.str s))
  | true {w} : B.truth w = .ok true → Or (.obj w) (.ok (.obj w))
  | false {w} : B.truth w = .ok false → Or (.obj w) (.ok (.str []))
  | raise {w e} : B.truth w = .error e → Or (.obj w) (.error (.py e))

/-- `do_longs(opts, text, longs, args)`: `text` is what follows the two dashes, `name` or `name=value`. -/
inductive Longs1 (longs : List (Item ω)) (opts : List (Got ω)) : PStr → List (Item ω) → Res ω → Prop
  /-- The name is wrong; `value` is `none` or the text after the first `=`. -/
  | name {p : PStr} {v : Option PStr} {args e} : 61 ∉ p → LongHasIs B p longs (.error e) → Longs1 longs opts (p ++ v.elim [] (61 :: ·)) args (.error e)
  | flag {p n args} : 61 ∉ p → LongHasIs B p longs (.ok (.no, n)) → Longs1 longs opts p args (.ok (opts ++ [.opt (cs "--" ++ n) (.str [])], args))
  | mustNot {p v n args} : 61 ∉ p → LongHasIs B p longs (.ok (.no, n)) →
      Longs1 longs opts (p ++ 61 :: v) args (.error (.getopt (cs "option --" ++ n ++ cs " must not have an argument") n))
  | here {p v n k args} : 61 ∉ p → LongHasIs B p longs (.ok (k, n)) → k ≠ .no →
      Longs1 longs opts (p ++ 61 :: v) args (.ok (opts ++ [.opt (cs "--" ++ n) (.str v)], args))
  | absent {p n args} : 61 ∉ p → LongHasIs B p longs (.ok (.maybe, n)) →
      Longs1 longs opts p args (.ok (opts ++ [.opt (cs "--" ++ n) (.str [])], args))
  | missing {p n} : 61 ∉ p → LongHasIs B p longs (.ok (.yes, n)) →
      Longs1 longs opts p [] (.error (.getopt (cs "option --" ++ n ++ cs " requires argument") n))
  | next {p n a v args} : 61 ∉ p → LongHasIs B p longs (.ok (.yes, n)) → Or B a (.ok v) →
      Longs1 longs opts p (a :: args) (.ok (opts ++ [.opt (cs "--" ++ n) v], args))
  | nextBad {p n a e args} : 61 ∉ p → LongHasIs B p longs (.ok (.yes, n)) → Or B a (.error e) → Longs1 longs opts p (a :: args) (.error e)

theorem split_eq (p : PStr) (v : Option PStr) (h : 61 ∉ p) :
    beforeEq (p ++ v.elim [] (61 :: ·)) = p ∧ afterEq (p ++ v.elim [] (61 :: ·)) = v := by
  induction p with
  | nil => cases v <;> simp [beforeEq, afterEq]
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    simp [beforeEq, afterEq, Ne.symm h.1, ih h.2]

theorem split_join : ∀ text : PStr, 61 ∉ beforeEq text ∧ text = beforeEq text ++ (afterEq text).elim [] (61 :: ·)
  | [] => by simp [beforeEq, afterEq]
  | c :: l => by
    have ih := split_join l
    by_cases h : c = 61
    · simp [beforeEq, afterEq, h]
    · simp only [beforeEq, afterEq, h, ite_false, List.mem_cons, not_or, List.cons_append]
      exact ⟨⟨Ne.symm h, ih.1⟩, congrArg _ ih.2⟩

theorem append_or (opts : List (Got ω)) (n : PStr) (a : Item ω) (args : List (Item ω)) :
    (∃ v, Or B a (.ok v) ∧ append B opts n a args = .ok (opts ++ [.opt (cs "--" ++ n) v], args)) ∨
    (∃ e, Or B a (.error e) ∧ append B opts n a args = .error e) := by
  cases a with
  | str s => exact .inl ⟨_, .str s, rfl⟩
  | obj w =>
    cases h : B.truth w with
    | error e => exact .inr ⟨_, .raise h, by simp [append, h]⟩
    | ok b => cases b with
      | true => exact .inl ⟨_, .true h, by simp [append, h]⟩
      | false => exact .inl ⟨_, .false h, by simp [append, h]⟩

theorem or_det {a : Item ω} {r r'} (h : Or B a r) (h' : Or B a r') : r = r' := by
  cases h <;> cases h' <;> simp_all

theorem doLongs_iff (longs : List (Item ω)) (opts : List (Got ω)) (text : PStr) (args : List (Item ω)) (r : Res ω) :
    Longs1 B longs opts text args r ↔ r = doLongs B opts text longs args := by
  simp only [doLongs]
  constructor
  · intro h
    have at' : ∀ {p v x}, 61 ∉ p → LongHasIs B p longs x → longHas B (beforeEq (p ++ v.elim [] (61 :: ·))) longs = x ∧
        afterEq (p ++ v.elim [] (61 :: ·)) = v := fun {p v x} h h' =>
      ⟨by rw [(split_eq p v h).1]; exact ((longHas_iff B _ _ _).1 h').symm, (split_eq p v h).2⟩
    have bare : ∀ {p x}, 61 ∉ p → LongHasIs B p longs x → longHas B (beforeEq p) longs = x ∧ afterEq p = none := fun {p x} h h' => by
      have := at' (v := none) h h'; simpa using this
    have with' : ∀ {p v x}, 61 ∉ p → LongHasIs B p longs x → longHas B (beforeEq (p ++ 61 :: v)) longs = x ∧ afterEq (p ++ 61 :: v) = some v :=
      fun {p v x} h h' => at' (v := some v) h h'
    cases h with
    | name h1 h2 => rw [(at' h1 h2).1]
    | flag h1 h2 => simp [bare h1 h2, append]
    | mustNot h1 h2 => simp [with' h1 h2, mustNot]
    | here h1 h2 h3 => simp [with' h1 h2, h3, append]
    | absent h1 h2 => simp [bare h1 h2, append]
    | missing h1 h2 => simp [bare h1 h2, requires]
    | @next p n a v args h1 h2 h3 =>
      simp only [bare h1 h2]
      rcases append_or B opts n a args with ⟨v', hv, he⟩ | ⟨e, hv, he⟩
      · have := Except.ok.inj (or_det B h3 hv); subst this; simp [he]
      · cases or_det B h3 hv
    | @nextBad p n a e args h1 h2 h3 =>
      simp only [bare h1 h2]
      rcases append_or B opts n a args with ⟨v', hv, he⟩ | ⟨e, hv, he⟩
      · cases or_det B h3 hv
      · have := Except.error.inj (or_det B h3 hv); subst this; simp [he]
  · rintro rfl
    obtain ⟨h1, h2⟩ := split_join text
    generalize hp : beforeEq text = p at h1 h2 ⊢
    generalize hv : afterEq text = v at h2 ⊢
    have hl := longHas_is B p longs
    rcases hh : longHas B p longs with e | ⟨k, n⟩ <;> rw [hh] at hl
    · rw [h2]; exact .name h1 hl
    dsimp only
    cases v with
    | none =>
      simp only [Option.elim, List.append_nil] at h2
      subst h2
      cases k with
      | no => simpa [append] using Longs1.flag h1 hl
      | maybe => simpa [append] using Longs1.absent h1 hl
      | yes =>
        cases args with
        | nil => simpa [requires] using Longs1.missing h1 hl
        | cons a args =>
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true, and_self]
          rcases append_or B opts n a args with ⟨v', hv, he⟩ | ⟨e, hv, he⟩ <;> rw [he]
          · exact .next h1 hl hv
          · exact .nextBad h1 hl hv
    | some v =>
      simp only [Option.elim] at h2
      rw [h2]
      by_cases hk : k = .no
      · subst hk; simpa [mustNot] using Longs1.mustNot h1 hl
      · simpa [hk, append] using Longs1.here h1 hl hk

/-- `do_shorts(opts, text, shorts, args)`: `text` is what follows the dash, a run of letters where the first that takes an argument takes the
rest of the text, or the next item if there is no rest. -/
inductive Shorts1 (shorts : PStr) : List (Got ω) → PStr → List (Item ω) → Res ω → Prop
  | done {opts args} : Shorts1 shorts opts [] args (.ok (opts, args))
  | flag {opts c text args r} : Kind shorts c .no → Shorts1 shorts (opts ++ [.opt [45, c] (.str [])]) text args r →
      Shorts1 shorts opts (c :: text) args r
  | here {opts c text k args} : Kind shorts c k → k ≠ .no → text ≠ [] →
      Shorts1 shorts opts (c :: text) args (.ok (opts ++ [.opt [45, c] (.str text)], args))
  | absent {opts c args} : Kind shorts c .maybe → Shorts1 shorts opts [c] args (.ok (opts ++ [.opt [45, c] (.str [])], args))
  | next {opts c a args} : Kind shorts c .yes → Shorts1 shorts opts [c] (a :: args) (.ok (opts ++ [.opt [45, c] a], args))
  | missing {opts c} : Kind shorts c .yes →
      Shorts1 shorts opts [c] [] (.error (.getopt (cs "option -" ++ [c] ++ cs " requires argument") [c]))
  | unknown {opts c text args} : c = 58 ∨ c ∉ shorts →
      Shorts1 shorts opts (c :: text) args (.error (.getopt (cs "option -" ++ [c] ++ cs " not recognized") [c]))

theorem doShorts_iff (shorts : PStr) : ∀ (text : PStr) (opts : List (Got ω)) (args : List (Item ω)) (r : Res ω),
    Shorts1 shorts opts text args r ↔ r = doShorts shorts opts text args := by
  intro text
  have known : ∀ {c k}, shortHasArg c shorts = some k → shortHas c shorts = .ok k := fun h => by rw [shortHas, h]
  have unknown : ∀ {c}, shortHasArg c shorts = none → shortHas c shorts = .error (notRecognized1 c) := fun h => by rw [shortHas, h]
  induction text with
  | nil => exact fun opts args r => ⟨fun h => by cases h; rfl, by rintro rfl; exact .done⟩
  | cons c text ih =>
    intro opts args r
    constructor
    · intro h
      cases h with
      | flag h1 h2 => simp only [doShorts, known ((kind_iff ..).1 h1)]; exact (ih ..).1 h2
      | @here _ _ _ k _ h1 h2 h3 => simp only [doShorts, known ((kind_iff ..).1 h1)]; cases k <;> simp_all
      | absent h1 => simp only [doShorts, known ((kind_iff ..).1 h1)]; rfl
      | next h1 => simp only [doShorts, known ((kind_iff ..).1 h1)]; rfl
      | missing h1 => simp only [doShorts, known ((kind_iff ..).1 h1)]; rfl
      | unknown h1 => simp only [doShorts, unknown ((unknown_iff ..).1 h1)]; rfl
    · rintro rfl
      simp only [doShorts]
      cases hc : shortHasArg c shorts with
      | none => rw [unknown hc]; exact .unknown ((unknown_iff ..).2 hc)
      | some k =>
        rw [known hc]
        have hk := (kind_iff ..).2 hc
        cases k with
        | no => exact .flag hk ((ih ..).2 rfl)
        | yes =>
          cases text with
          | nil => cases args with
            | nil => exact .missing hk
            | cons a args => exact .next hk
          | cons d text => exact .here hk (by simp) (by simp)
        | maybe =>
          cases text with
          | nil => exact .absent hk
          | cons d text => exact .here hk (by simp) (by simp)

/-! ### The two loops -/

/-- The items left after a word are never more than before it. -/
theorem doLongs_length {opts opts' : List (Got ω)} {text : PStr} {longs args args' : List (Item ω)}
    (h : doLongs B opts text longs args = .ok (opts', args')) : args'.length ≤ args.length := by
  have := (doLongs_iff B longs opts text args _).2 h.symm
  cases this <;> simp
theorem doShorts_length {shorts : PStr} {opts opts' : List (Got ω)} {text : PStr} {args args' : List (Item ω)}
    (h : doShorts shorts opts text args = .ok (opts', args')) : args'.length ≤ args.length := by
  have key : ∀ r, Shorts1 shorts opts text args r → r = .ok (opts', args') → args'.length ≤ args.length := by
    clear h
    intro r hr
    induction hr with
    | flag _ _ ih => exact ih
    | _ => intro hr; cases hr <;> simp
  exact key _ ((doShorts_iff shorts text opts args _).2 rfl) h

/-- A string that is no option: it does not start with a dash, or is one. -/
def Plain (a : PStr) : Prop := a.head? ≠ some 45 ∨ a = [45]

/-- The word `a` is an option word; reading it, with `args` after it, gives `r`. -/
inductive Word (shorts : PStr) (longs : List (Item ω)) (opts : List (Got ω)) : PStr → List (Item ω) → Res ω → Prop
  | long {text args r} : text ≠ [] → Longs1 B longs opts text args r → Word shorts longs opts (45 :: 45 :: text) args r
  | short {c text args r} : c ≠ 45 → Shorts1 shorts opts (c :: text) args r → Word shorts longs opts (45 :: c :: text) args r

/-- `getopt` after `opts` have been read, with `args` left. -/
inductive Scan (shorts : PStr) (longs : List (Item ω)) : List (Got ω) → List (Item ω) → Res ω → Prop
  | nil {opts} : Scan shorts longs opts [] (.ok (opts, []))
  | dashes {opts rest} : Scan shorts longs opts (.str [45, 45] :: rest) (.ok (opts, rest))
  | plain {opts a rest} : Plain a → Scan shorts longs opts (.str a :: rest) (.ok (opts, .str a :: rest))
  | obj {opts w rest} : B.starts w = none → Scan shorts longs opts (.obj w :: rest) (.ok (opts, .obj w :: rest))
  | objBad {opts w rest e} : B.starts w = some e → Scan shorts longs opts (.obj w :: rest) (.error (.py e))
  | word {opts a rest opts' args r} : Word B shorts longs opts a rest (.ok (opts', args)) → Scan shorts longs opts' args r →
      Scan shorts longs opts (.str a :: rest) r
  | bad {opts a rest e} : Word B shorts longs opts a rest (.error e) → Scan shorts longs opts (.str a :: rest) (.error e)

/-- The items of `longopts`: a string is one name. -/
inductive LongsIs : Longs ω → Except PyExc (List (Item ω)) → Prop
  | one (s) : LongsIs (.one s) (.ok [.str s])
  | many (r) : LongsIs (.many r) r

/-- `getopt(args, shorts, longs)`. -/
inductive GetoptIs (args : List (Item ω)) (shorts : PStr) (longs : Longs ω) : Res ω → Prop
  | raise {e} : LongsIs longs (.error e) → GetoptIs args shorts longs (.error (.py e))
  | scan {l r} : LongsIs longs (.ok l) → Scan B shorts l [] args r → GetoptIs args shorts longs r

/-- One pass over a word that starts with a dash and is neither `-` nor `--`. -/
def readWord (shorts : PStr) (longs : List (Item ω)) (opts : List (Got ω)) (a : PStr) (rest : List (Item ω)) : Res ω :=
  if a.take 2 = [45, 45] then doLongs B opts (a.drop 2) longs rest else doShorts shorts opts (a.drop 1) rest

theorem shape (a : PStr) : Plain a ∨ a = [45, 45] ∨ (∃ t, t ≠ [] ∧ a = 45 :: 45 :: t) ∨ ∃ c t, c ≠ 45 ∧ a = 45 :: c :: t := by
  match a with
  | [] => exact .inl (.inl (by simp))
  | [c] => by_cases h : c = 45 <;> simp [Plain, h]
  | c :: d :: t =>
    by_cases h : c = 45
    · by_cases h' : d = 45
      · by_cases h2 : t = [] <;> simp [h, h', h2]
      · simp [h, h']
    · simp [Plain, h]

theorem plain_not {a : PStr} (h : Plain a) : a ≠ [45, 45] ∧ a.take 2 ≠ [45, 45] ∧ ¬ (a.take 1 = [45] ∧ a ≠ [45]) := by
  rcases h with h | rfl
  · match a with
    | [] => simp
    | [c] => simp at h; simp [h]
    | c :: d :: t => simp at h; simp [h]
  · decide

theorem word_iff (shorts : PStr) (longs : List (Item ω)) (opts : List (Got ω)) (a : PStr) (rest : List (Item ω)) (r : Res ω) :
    Word B shorts longs opts a rest r ↔ ¬ Plain a ∧ a ≠ [45, 45] ∧ r = readWord B shorts longs opts a rest := by
  constructor
  · intro h
    cases h with
    | long h1 h2 => exact ⟨by simp [Plain], by simp [h1], by simpa [readWord] using (doLongs_iff ..).1 h2⟩
    | short h1 h2 => exact ⟨by simp [Plain], by simp [h1], by simpa [readWord, h1] using (doShorts_iff ..).1 h2⟩
  · rintro ⟨h1, h2, rfl⟩
    rcases shape a with h | h | ⟨t, ht, rfl⟩ | ⟨c, t, hc, rfl⟩
    · exact absurd h h1
    · exact absurd h h2
    · exact .long ht (by simpa [readWord] using (doLongs_iff B longs opts t rest _).2 rfl)
    · exact .short hc (by simpa [readWord, hc] using (doShorts_iff shorts (c :: t) opts rest _).2 rfl)

theorem readWord_length {shorts : PStr} {longs : List (Item ω)} {opts opts' : List (Got ω)} {a : PStr} {rest args : List (Item ω)}
    (h : readWord B shorts longs opts a rest = .ok (opts', args)) : args.length ≤ rest.length := by
  unfold readWord at h
  split at h
  · exact doLongs_length B h
  · exact doShorts_length h

theorem opt_not {a : PStr} (h : ¬ Plain a) : a.take 1 = [45] ∧ a ≠ [45] := by
  rcases shape a with h' | rfl | ⟨t, ht, rfl⟩ | ⟨c, t, hc, rfl⟩
  · exact absurd h' h
  all_goals simp

theorem loop_iff (shorts : PStr) (longs : List (Item ω)) : ∀ (n : Nat) (opts : List (Got ω)) (args : List (Item ω)) (r : Res ω),
    args.length < n → (Scan B shorts longs opts args r ↔ r = loop B shorts longs n opts args)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, opts, [], r, _ => ⟨fun h => by cases h; rfl, by rintro rfl; exact .nil⟩
  | n + 1, opts, .obj w :: rest, r, _ => by
    rw [loop]
    constructor
    · intro h; cases h <;> simp [*]
    · rintro rfl
      cases h : B.starts w with
      | none => exact .obj h
      | some e => exact .objBad h
  | n + 1, opts, .str a :: rest, r, hn => by
    simp only [List.length_cons] at hn
    by_cases hp : Plain a
    · rw [loop, ite_eq_right (plain_not hp).2.2]
      constructor
      · intro h
        cases h with
        | dashes => simp [Plain] at hp
        | plain => rfl
        | word h => exact absurd hp ((word_iff ..).1 h).1
        | bad h => exact absurd hp ((word_iff ..).1 h).1
      · rintro rfl; exact .plain hp
    rw [loop, ite_eq_left (opt_not hp)]
    by_cases hd : a = [45, 45]
    · subst hd
      constructor
      · intro h
        cases h with
        | dashes => rfl
        | plain h => exact absurd h hp
        | word h => exact absurd rfl ((word_iff ..).1 h).2.1
        | bad h => exact absurd rfl ((word_iff ..).1 h).2.1
      · rintro rfl; exact .dashes
    rw [ite_eq_right hd]
    change _ ↔ r = match readWord B shorts longs opts a rest with | .error e => .error e | .ok (opts, args) => loop B shorts longs n opts args
    rcases hw : readWord B shorts longs opts a rest with e | ⟨opts', args⟩
    · constructor
      · intro h
        cases h with
        | dashes => exact absurd rfl hd
        | plain h => exact absurd h hp
        | word h => have := ((word_iff ..).1 h).2.2; rw [hw] at this; cases this
        | bad h => have := ((word_iff ..).1 h).2.2; rw [hw] at this; cases this; rfl
      · rintro rfl; exact .bad ((word_iff ..).2 ⟨hp, hd, hw.symm⟩)
    · have hl := readWord_length B hw
      have ih := loop_iff shorts longs n opts' args r (by omega)
      constructor
      · intro h
        cases h with
        | dashes => exact absurd rfl hd
        | plain h => exact absurd h hp
        | word h h2 => have := ((word_iff ..).1 h).2.2; rw [hw] at this; cases this; exact ih.1 h2
        | bad h => have := ((word_iff ..).1 h).2.2; rw [hw] at this; cases this
      · intro h; exact .word ((word_iff ..).2 ⟨hp, hd, hw.symm⟩) (ih.2 h)

theorem longs_cases (longs : Longs ω) : (∃ e, longs.list = .error (.py e) ∧ ∀ r, LongsIs longs r ↔ r = .error e) ∨
    ∃ l, longs.list = .ok l ∧ ∀ r, LongsIs longs r ↔ r = .ok l := by
  cases longs with
  | one s => exact .inr ⟨_, rfl, fun r => ⟨fun h => by cases h; rfl, by rintro rfl; exact .one s⟩⟩
  | many r =>
    cases r with
    | error e => exact .inl ⟨e, rfl, fun r => ⟨fun h => by cases h; rfl, by rintro rfl; exact .many _⟩⟩
    | ok l => exact .inr ⟨l, rfl, fun r => ⟨fun h => by cases h; rfl, by rintro rfl; exact .many _⟩⟩

theorem getopt_iff (args : List (Item ω)) (shorts : PStr) (longs : Longs ω) (r : Res ω) :
    GetoptIs B args shorts longs r ↔ r = getopt B args shorts longs := by
  rw [getopt]
  rcases longs_cases longs with ⟨e, h1, h2⟩ | ⟨l, h1, h2⟩ <;> rw [h1]
  · constructor
    · intro h
      cases h with
      | raise h => cases (h2 _).1 h; rfl
      | scan h => cases (h2 _).1 h
    · rintro rfl; exact .raise ((h2 _).2 rfl)
  · refine Iff.trans ?_ (loop_iff B shorts l _ [] args r (Nat.lt_succ_self _))
    constructor
    · intro h
      cases h with
      | raise h => cases (h2 _).1 h
      | scan h h' => cases (h2 _).1 h; exact h'
    · exact fun h => .scan ((h2 _).2 rfl) h

/-- `gnu_getopt` after `opts` have been read and the items `prog` have been passed over, with `args` left. In the mode `order` the items passed
over go into `opts` when the next option word comes; in the mode `first` the first item that is no option ends the search. -/
inductive Gnu (m : Mode) (shorts : PStr) (longs : List (Item ω)) : List (Got ω) → List (Item ω) → List (Item ω) → Res ω → Prop
  | nil {opts prog} : Gnu m shorts longs opts prog [] (.ok (opts, prog))
  | dashes {opts prog rest} : Gnu m shorts longs opts prog (.str [45, 45] :: rest) (.ok (opts, prog ++ rest))
  | stop {opts prog a rest} : m = .first → Plain a → Gnu m shorts longs opts prog (.str a :: rest) (.ok (opts, prog ++ .str a :: rest))
  | pass {opts prog a rest r} : m ≠ .first → Plain a → Gnu m shorts longs opts (prog ++ [.str a]) rest r →
      Gnu m shorts longs opts prog (.str a :: rest) r
  | objBad {opts prog w rest e} : B.slices w = some e → Gnu m shorts longs opts prog (.obj w :: rest) (.error (.py e))
  | objStop {opts prog w rest} : B.slices w = none → m = .first → Gnu m shorts longs opts prog (.obj w :: rest) (.ok (opts, prog ++ .obj w :: rest))
  | objPass {opts prog w rest r} : B.slices w = none → m ≠ .first → Gnu m shorts longs opts (prog ++ [.obj w]) rest r →
      Gnu m shorts longs opts prog (.obj w :: rest) r
  | word {opts prog a rest opts' args r} : m ≠ .order ∨ prog = [] → Word B shorts longs opts a rest (.ok (opts', args)) →
      Gnu m shorts longs opts' prog args r → Gnu m shorts longs opts prog (.str a :: rest) r
  | bad {opts prog a rest e} : m ≠ .order ∨ prog = [] → Word B shorts longs opts a rest (.error e) →
      Gnu m shorts longs opts prog (.str a :: rest) (.error e)
  | flush {opts prog a rest opts' args r} : m = .order → prog ≠ [] → Word B shorts longs (opts ++ [.args prog]) a rest (.ok (opts', args)) →
      Gnu m shorts longs opts' [] args r → Gnu m shorts longs opts prog (.str a :: rest) r
  | flushBad {opts prog a rest e} : m = .order → prog ≠ [] → Word B shorts longs (opts ++ [.args prog]) a rest (.error e) →
      Gnu m shorts longs opts prog (.str a :: rest) (.error e)

/-- What `shortopts` and the environment ask for: a `-` or `+` at the front, which is dropped, or `POSIXLY_CORRECT`. -/
inductive ModeIs (posix : Bool) : PStr → PStr → Mode → Prop
  | order (s) : ModeIs posix (cs "-" ++ s) s .order
  | first (s) : ModeIs posix (cs "+" ++ s) s .first
  | env {s} : s.head? ≠ some 45 → s.head? ≠ some 43 → posix = true → ModeIs posix s s .first
  | mixed {s} : s.head? ≠ some 45 → s.head? ≠ some 43 → posix = false → ModeIs posix s s .mixed

/-- `gnu_getopt(args, shorts, longs)`. -/
inductive GnuGetoptIs (posix : Bool) (args : List (Item ω)) (shorts : PStr) (longs : Longs ω) : Res ω → Prop
  | raise {e} : LongsIs longs (.error e) → GnuGetoptIs posix args shorts longs (.error (.py e))
  | scan {l s m r} : LongsIs longs (.ok l) → ModeIs posix shorts s m → Gnu B m s l [] [] args r → GnuGetoptIs posix args shorts longs r

theorem mode_iff (posix : Bool) (shorts s : PStr) (m : Mode) : ModeIs posix shorts s m ↔ (s, m) = modeOf posix shorts := by
  match shorts with
  | [] => constructor
          · intro h; cases h <;> simp_all [modeOf]
          · intro h; cases posix <;> simp [modeOf] at h <;> obtain ⟨rfl, rfl⟩ := h
            · exact .mixed (by simp) (by simp) rfl
            · exact .env (by simp) (by simp) rfl
  | c :: l =>
    by_cases h1 : c = 45
    · subst h1
      constructor
      · intro h; cases h <;> simp_all [modeOf]
      · intro h; simp only [modeOf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .order _
    by_cases h2 : c = 43
    · subst h2
      constructor
      · intro h; cases h <;> simp_all [modeOf]
      · intro h; simp only [modeOf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .first _
    have hm : modeOf posix (c :: l) = (c :: l, if posix then .first else .mixed) := by
      unfold modeOf; split <;> simp_all
    rw [hm]
    constructor
    · intro h
      cases h with
      | order => exact absurd rfl h1
      | first => exact absurd rfl h2
      | env _ _ h => simp [h]
      | mixed _ _ h => simp [h]
    · intro h
      cases posix <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact .mixed (by simp [h1]) (by simp [h2]) rfl
      · exact .env (by simp [h1]) (by simp [h2]) rfl

theorem gnuLoop_word (m : Mode) (shorts : PStr) (longs : List (Item ω)) (n : Nat) (opts : List (Got ω)) (prog rest : List (Item ω)) {a : PStr}
    (hp : ¬ Plain a) (hd : a ≠ [45, 45]) : gnuLoop B m shorts longs (n + 1) opts prog (.str a :: rest) =
      match readWord B shorts longs (flush m opts prog).1 a rest with
      | .error e => .error e
      | .ok (opts', args) => gnuLoop B m shorts longs n opts' (flush m opts prog).2 args := by
  rw [gnuLoop, ite_eq_right hd, readWord]
  by_cases h2 : a.take 2 = [45, 45]
  · rw [ite_eq_left h2, ite_eq_left h2]
    rcases doLongs B (flush m opts prog).1 (a.drop 2) longs rest with _ | ⟨_, _⟩ <;> rfl
  · rw [ite_eq_right h2, ite_eq_left (opt_not hp), ite_eq_right h2]
    rcases doShorts shorts (flush m opts prog).1 (a.drop 1) rest with _ | ⟨_, _⟩ <;> rfl

theorem gnuLoop_iff (m : Mode) (shorts : PStr) (longs : List (Item ω)) : ∀ (n : Nat) (opts : List (Got ω)) (prog args : List (Item ω))
    (r : Res ω), args.length < n → (Gnu B m shorts longs opts prog args r ↔ r = gnuLoop B m shorts longs n opts prog args)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, opts, prog, [], r, _ => ⟨fun h => by cases h; rfl, by rintro rfl; exact .nil⟩
  | n + 1, opts, prog, .obj w :: rest, r, hn => by
    simp only [List.length_cons] at hn
    have ih := gnuLoop_iff m shorts longs n opts (prog ++ [.obj w]) rest r (by omega)
    rw [gnuLoop]
    cases hw : B.slices w with
    | some e =>
      constructor
      · intro h; cases h <;> simp_all
      · rintro rfl; exact .objBad hw
    | none =>
      dsimp only
      by_cases hm : m = .first
      · rw [ite_eq_left hm]
        constructor
        · intro h; cases h <;> simp_all
        · rintro rfl; exact .objStop hw hm
      · rw [ite_eq_right hm]
        constructor
        · intro h
          cases h with
          | objBad h => rw [hw] at h; cases h
          | objStop _ h => exact absurd h hm
          | objPass _ _ h => exact ih.1 h
        · exact fun h => .objPass hw hm (ih.2 h)
  | n + 1, opts, prog, .str a :: rest, r, hn => by
    simp only [List.length_cons] at hn
    have notWord : Plain a ∨ a = [45, 45] → ∀ o x, ¬ Word B shorts longs o a rest x := fun h o x hw => by
      obtain ⟨h1, h2, _⟩ := (word_iff ..).1 hw; exact h.elim h1 h2
    by_cases hp : Plain a
    · have ih := gnuLoop_iff m shorts longs n opts (prog ++ [.str a]) rest r (by omega)
      have nw := notWord (.inl hp)
      obtain ⟨p1, p2, p3⟩ := plain_not hp
      rw [gnuLoop, ite_eq_right p1, ite_eq_right p2, ite_eq_right p3]
      by_cases hm : m = .first
      · rw [ite_eq_left hm]
        constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl p1
          | stop => rfl
          | pass h => exact absurd hm h
          | word _ h | bad _ h | flush _ _ h | flushBad _ _ h => exact absurd h (nw _ _)
        · rintro rfl; exact .stop hm hp
      · rw [ite_eq_right hm]
        constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl p1
          | stop h => exact absurd h hm
          | pass _ _ h => exact ih.1 h
          | word _ h | bad _ h | flush _ _ h | flushBad _ _ h => exact absurd h (nw _ _)
        · exact fun h => .pass hm hp (ih.2 h)
    by_cases hd : a = [45, 45]
    · subst hd
      have nw := notWord (.inr rfl)
      rw [gnuLoop, ite_eq_left rfl]
      constructor
      · intro h
        cases h with
        | dashes => rfl
        | stop _ h => exact absurd h hp
        | pass _ h => exact absurd h hp
        | word _ h | bad _ h | flush _ _ h | flushBad _ _ h => exact absurd h (nw _ _)
      · rintro rfl; exact .dashes
    rw [gnuLoop_word B m shorts longs n opts prog rest hp hd]
    have at' : ∀ {o x}, Word B shorts longs o a rest x → x = readWord B shorts longs o a rest := fun h => ((word_iff ..).1 h).2.2
    by_cases hf : m = .order ∧ prog ≠ []
    · obtain ⟨rfl, hf⟩ := hf
      have hno : ¬ (Mode.order ≠ .order ∨ prog = []) := by rintro (h | h); exact h rfl; exact hf h
      have hfl : flush .order opts prog = (opts ++ [.args prog], []) := by simp [flush, hf]
      rw [hfl]
      dsimp only
      rcases hw : readWord B shorts longs (opts ++ [.args prog]) a rest with e | ⟨opts', args⟩ <;> rw [hw]
      · constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl hd
          | stop _ h => exact absurd h hp
          | pass _ h => exact absurd h hp
          | word h | bad h => exact absurd h hno
          | flush _ _ h => have := at' h; rw [hw] at this; cases this
          | flushBad _ _ h => have := at' h; rw [hw] at this; cases this; rfl
        · rintro rfl; exact .flushBad rfl hf ((word_iff ..).2 ⟨hp, hd, hw.symm⟩)
      · have hl := readWord_length B hw
        have ih := gnuLoop_iff .order shorts longs n opts' [] args r (by omega)
        constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl hd
          | stop _ h => exact absurd h hp
          | pass _ h => exact absurd h hp
          | word h | bad h => exact absurd h hno
          | flush _ _ h h2 => have := at' h; rw [hw] at this; cases this; exact ih.1 h2
          | flushBad _ _ h => have := at' h; rw [hw] at this; cases this
        · exact fun h => .flush rfl hf ((word_iff ..).2 ⟨hp, hd, hw.symm⟩) (ih.2 h)
    · have hno : m ≠ .order ∨ prog = [] := by
        by_cases h : m = .order
        · exact .inr (Classical.not_not.1 fun h' => hf ⟨h, h'⟩)
        · exact .inl h
      have hfl : flush m opts prog = (opts, prog) := by rw [flush, ite_eq_right hf]
      rw [hfl]
      dsimp only
      rcases hw : readWord B shorts longs opts a rest with e | ⟨opts', args⟩
      · constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl hd
          | stop _ h => exact absurd h hp
          | pass _ h => exact absurd h hp
          | word _ h => have := at' h; rw [hw] at this; cases this
          | bad _ h => have := at' h; rw [hw] at this; cases this; rfl
          | flush h1 h2 => exact absurd ⟨h1, h2⟩ hf
          | flushBad h1 h2 => exact absurd ⟨h1, h2⟩ hf
        · rintro rfl; exact .bad hno ((word_iff ..).2 ⟨hp, hd, hw.symm⟩)
      · have hl := readWord_length B hw
        have ih := gnuLoop_iff m shorts longs n opts' prog args r (by omega)
        constructor
        · intro h
          cases h with
          | dashes => exact absurd rfl hd
          | stop _ h => exact absurd h hp
          | pass _ h => exact absurd h hp
          | word _ h h2 => have := at' h; rw [hw] at this; cases this; exact ih.1 h2
          | bad _ h => have := at' h; rw [hw] at this; cases this
          | flush h1 h2 => exact absurd ⟨h1, h2⟩ hf
          | flushBad h1 h2 => exact absurd ⟨h1, h2⟩ hf
        · exact fun h => .word hno ((word_iff ..).2 ⟨hp, hd, hw.symm⟩) (ih.2 h)

theorem gnuGetopt_iff (posix : Bool) (args : List (Item ω)) (shorts : PStr) (longs : Longs ω) (r : Res ω) :
    GnuGetoptIs B posix args shorts longs r ↔ r = gnuGetopt B posix args shorts longs := by
  rw [gnuGetopt]
  rcases longs_cases longs with ⟨e, h1, h2⟩ | ⟨l, h1, h2⟩ <;> rw [h1]
  · constructor
    · intro h
      cases h with
      | raise h => cases (h2 _).1 h; rfl
      | scan h => cases (h2 _).1 h
    · rintro rfl; exact .raise ((h2 _).2 rfl)
  · refine Iff.trans ?_ (gnuLoop_iff B _ _ l _ [] [] args r (Nat.lt_succ_self _))
    constructor
    · intro h
      cases h with
      | raise h => cases (h2 _).1 h
      | scan h hm h' =>
        cases (h2 _).1 h
        have := (mode_iff ..).1 hm
        rw [← this]; exact h'
    · exact fun h => .scan ((h2 _).2 rfl) ((mode_iff ..).2 rfl) h

end

end PyLean.CoreLibs.GetoptObj
