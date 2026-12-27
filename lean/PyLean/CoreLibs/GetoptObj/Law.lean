import PyLean.CoreLibs.GetoptObj.Spec

/-! What the documentation of getopt promises: options written in the documented syntax come back, abbreviations, and how the modes of
`gnu_getopt` and `getopt` are related. -/

namespace PyLean.CoreLibs.GetoptObj

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (HasArg shortHasArg beforeEq)

/-! ### Abbreviations -/

/-- A long option as `longopts` has it: `name`, `name=` or `name=?`. -/
def suffix : HasArg → PStr | .no => [] | .yes => cs "=" | .maybe => cs "=?"
def enc (d : PStr × HasArg) : PStr := d.1 ++ suffix d.2

/-- Long options with different names, none with a `=`. -/
structure Decls (L : List (PStr × HasArg)) : Prop where
  nodup : (L.map (·.1)).Nodup
  noEq : ∀ d ∈ L, 61 ∉ d.1

/-- `p` stands for the option `n` of the kind `k`: it is the name, or a prefix of this name and of no other. -/
def Names (L : List (PStr × HasArg)) (p n : PStr) (k : HasArg) : Prop :=
  (n, k) ∈ L ∧ p <+: n ∧ (p = n ∨ ∀ d ∈ L, p <+: d.1 → d.1 = n)

section
variable {ω : Type} (B : Behave ω)

def longsOf (L : List (PStr × HasArg)) : List (Item ω) := L.map fun d => .str (enc d)

theorem strs_longsOf (L : List (PStr × HasArg)) : strs (longsOf (ω := ω) L) = L.map enc := by
  induction L with
  | nil => rfl
  | cons d L ih => simpa [strs, longsOf] using ih

theorem suffix_cases (k : HasArg) : suffix k = [] ∨ ∃ t, suffix k = 61 :: t := by cases k <;> simp [suffix, cs]

theorem append_inj_eq {a b x y : PStr} (ha : 61 ∉ a) (hb : 61 ∉ b) (hx : x = [] ∨ ∃ t, x = 61 :: t) (hy : y = [] ∨ ∃ t, y = 61 :: t)
    (h : a ++ x = b ++ y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, h⟩
    | cons c b =>
      rcases hx with rfl | ⟨t, rfl⟩
      · simp at h
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1 (by simp only [List.mem_cons, not_or] at hb; exact hb.1)
  | cons c a ih =>
    cases b with
    | nil =>
      rcases hy with rfl | ⟨t, rfl⟩
      · simp at h
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd h.1.symm (by simp only [List.mem_cons, not_or] at ha; exact ha.1)
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at ha hb
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := ih ha.2 hb.2 h
      exact ⟨by rw [h1], h2⟩

theorem prefix_enc {p : PStr} {d : PStr × HasArg} (hp : 61 ∉ p) : p <+: enc d ↔ p <+: d.1 := by
  constructor
  · intro h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append d.1 (suffix d.2)) with h' | ⟨q, rfl⟩
    · exact h'
    · rw [enc, List.prefix_append_right_inj] at h
      rcases suffix_cases d.2 with h2 | ⟨t, h2⟩ <;> rw [h2] at h
      · simp at h; simp [h]
      · cases q with
        | nil => simp
        | cons c q =>
          obtain ⟨_, h⟩ := h
          simp only [List.cons_append, List.cons.injEq] at h
          exact absurd (by simp [h.1]) hp
  · exact fun h => h.trans (List.prefix_append _ _)

theorem mem_enc {L : List (PStr × HasArg)} (hL : Decls L) {p : PStr} (hp : 61 ∉ p) (k : HasArg) :
    p ++ suffix k ∈ L.map enc ↔ (p, k) ∈ L := by
  constructor
  · intro h
    obtain ⟨⟨n, j⟩, hd, he⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := append_inj_eq (hL.noEq _ hd) hp (suffix_cases j) (suffix_cases k) he
    dsimp only at h1; subst h1
    have : j = k := by cases j <;> cases k <;> simp [suffix, cs] at h2 <;> rfl
    exact this ▸ hd
  · exact fun h => List.mem_map.2 ⟨_, h, rfl⟩

theorem kind_unique {L : List (PStr × HasArg)} (hL : (L.map (·.1)).Nodup) {n : PStr} {j k : HasArg} (h : (n, j) ∈ L) (h' : (n, k) ∈ L) : j = k := by
  induction L with
  | nil => simp at h
  | cons d L ih =>
    simp only [List.map_cons, List.nodup_cons] at hL
    rcases List.mem_cons.1 h with e | e <;> rcases List.mem_cons.1 h' with e' | e'
    · rw [← e] at e'; exact ((Prod.mk.injEq ..).mp e').2.symm
    · exact absurd (List.mem_map.2 ⟨_, e', by rw [← e]⟩) hL.1
    · exact absurd (List.mem_map.2 ⟨_, e, by rw [← e']⟩) hL.1
    · exact ih hL.2 e e'

theorem fits_longsOf (L : List (PStr × HasArg)) {p : PStr} (hp : 61 ∉ p) :
    fits p (longsOf (ω := ω) L) = (L.filter fun d => p.isPrefixOf d.1).map enc := by
  rw [fits, strs_longsOf, List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  rw [Function.comp, Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
  exact prefix_enc hp

/-- The abbreviation rule: for declared options `L`, `long_has_args` gives the full name and the kind that `p` stands for and nothing else;
and it says "not recognized" exactly if `p` begins no name. In every other case it raises that `p` is not unique. -/
theorem longHas_names {L : List (PStr × HasArg)} (hL : Decls L) {p : PStr} (hp : 61 ∉ p) :
    (∀ n k, longHas B p (longsOf L) = .ok (k, n) ↔ Names L p n k) ∧
    (longHas B p (longsOf L) = .error (notRecognized p) ↔ ∀ d ∈ L, ¬ p <+: d.1) := by
  have no : ∀ w : ω, .obj w ∈ longsOf L → B.starts w = none := by simp [longsOf]
  obtain ⟨a1, a2, a3, a4⟩ := (longHas_is B p (longsOf L)).2 no
  rw [strs_longsOf] at a1 a2 a3 a4
  have m0 := mem_enc hL hp .no
  have m1 := mem_enc hL hp .yes
  have m2 := mem_enc hL hp .maybe
  simp only [suffix, List.append_nil] at m0 m1 m2
  by_cases hn : ∃ k, (p, k) ∈ L
  · obtain ⟨k0, h0⟩ := hn
    have un : ∀ k, (p, k) ∈ L ↔ k = k0 := fun k => ⟨fun h => kind_unique hL.nodup h h0, by rintro rfl; exact h0⟩
    have he : longHas B p (longsOf L) = .ok (k0, p) := by
      cases k0 with
      | no => exact a1 (m0.2 h0)
      | yes => exact a2 (by rw [m0, un]; simp) (m1.2 h0)
      | maybe => exact a3 (by rw [m0, un]; simp) (by rw [m1, un]; simp) (m2.2 h0)
    rw [he]
    refine ⟨fun n k => ?_, by simp only [reduceCtorEq, false_iff]; exact fun h => h _ h0 (List.prefix_refl _)⟩
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨h0, List.prefix_refl _, .inl rfl⟩
    · rintro ⟨h1, h2, h3⟩
      have : p = n := h3.elim id fun h => h _ h0 (List.prefix_refl _)
      subst this
      exact ⟨((un _).1 h1).symm, rfl⟩
  · obtain ⟨b0, b1, b2, b3, b4⟩ := a4 (fun h => hn ⟨_, m0.1 h⟩) (fun h => hn ⟨_, m1.1 h⟩) (fun h => hn ⟨_, m2.1 h⟩)
    rw [fits_longsOf L hp] at b0 b1 b2 b3 b4
    have mem : ∀ d, d ∈ L.filter (fun d => p.isPrefixOf d.1) ↔ d ∈ L ∧ p <+: d.1 := fun d => by
      rw [List.mem_filter, List.isPrefixOf_iff_prefix]
    have nd : ((L.filter fun d => p.isPrefixOf d.1).map (·.1)).Nodup := hL.nodup.sublist (List.filter_sublist.map _)
    generalize hF : L.filter (fun d => p.isPrefixOf d.1) = F at b0 b1 b2 b3 b4 mem nd
    have ne : ∀ {n k}, Names L p n k → (n, k) ∈ F ∧ ∀ d ∈ F, d.1 = n := fun {n k} h =>
      ⟨(mem _).2 ⟨h.1, h.2.1⟩, fun d hd => by
        rcases h.2.2 with e | e
        · exact absurd ⟨k, e ▸ h.1⟩ hn
        · exact e d ((mem _).1 hd).1 ((mem _).1 hd).2⟩
    match F with
    | [] =>
      rw [b0 rfl]
      refine ⟨fun n k => ?_, ?_⟩
      · simp only [reduceCtorEq, false_iff]; exact fun h => by simpa using (ne h).1
      · exact ⟨fun _ d h h' => by simpa using (mem d).2 ⟨h, h'⟩, fun _ => rfl⟩
    | [(m, j)] =>
      have hm := (mem (m, j)).1 (by simp)
      have hq := hL.noEq _ hm.1
      have he : longHas B p (longsOf L) = .ok (j, m) := by
        cases j with
        | no =>
          refine b3 m (by simp [enc, suffix]) ?_ ?_ <;> rintro ⟨t, h⟩ <;> exact hq (by simp only; rw [← h]; simp [cs])
        | yes => exact b2 m rfl
        | maybe => exact b1 m rfl
      rw [he]
      refine ⟨fun n k => ?_, by simp only [reduceCtorEq, false_iff]; exact fun h => h _ hm.1 hm.2⟩
      simp only [Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨hm.1, hm.2, .inr fun d h h' => ?_⟩
        have := (mem d).2 ⟨h, h'⟩
        simp only [List.mem_singleton] at this
        rw [this]
      · intro h
        have := (ne h).1
        simp only [List.mem_singleton, Prod.mk.injEq] at this
        exact ⟨this.2.symm, this.1.symm⟩
    | a :: b :: l =>
      rw [b4 (by simp)]
      refine ⟨fun n k => ?_, ?_⟩
      · simp only [reduceCtorEq, false_iff]
        intro h
        have h1 := (ne h).2 a (by simp)
        have h2 := (ne h).2 b (by simp)
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
        exact nd.1.1 (h1.trans h2.symm)
      · have := (mem a).1 (by simp)
        constructor
        · intro h
          simp only [notRecognized, Except.error.injEq, Err.getopt.injEq, List.append_assoc, List.append_cancel_left_eq, and_true] at h
          have := congrArg (fun l => l.getD 5 0) h
          simp [cs] at this
        · exact fun h => absurd this.2 (h a this.1)

/-! ### The documented syntax -/

def flagOpts (l : PStr) : List (Got ω) := l.map fun c => .opt [45, c] (.str [])

/-- One option group as the documentation writes it, and what it says: letters without arguments in one word, `-abc`; the last letter of a
word with its argument, `-abcVALUE`, or in the next item; `--name`, `--name=VALUE`, or the value in the next item; and optional arguments,
only in the same word. A long name may be abbreviated. No option letter at the front of a word is a dash. -/
inductive Spell (shorts : PStr) (L : List (PStr × HasArg)) : List (Item ω) → List (Got ω) → Prop
  | flags {c l} : c ≠ 45 → (∀ d ∈ c :: l, Kind shorts d .no) → Spell shorts L [.str (45 :: c :: l)] (flagOpts (c :: l))
  | attached {l c v k} : (l ++ [c]).head? ≠ some 45 → (∀ d ∈ l, Kind shorts d .no) → Kind shorts c k → k ≠ .no → v ≠ [] →
      Spell shorts L [.str (45 :: (l ++ c :: v))] (flagOpts l ++ [.opt [45, c] (.str v)])
  | separate {l c a} : (l ++ [c]).head? ≠ some 45 → (∀ d ∈ l, Kind shorts d .no) → Kind shorts c .yes →
      Spell shorts L [.str (45 :: (l ++ [c])), a] (flagOpts l ++ [.opt [45, c] a])
  | without {l c} : (l ++ [c]).head? ≠ some 45 → (∀ d ∈ l, Kind shorts d .no) → Kind shorts c .maybe →
      Spell shorts L [.str (45 :: (l ++ [c]))] (flagOpts l ++ [.opt [45, c] (.str [])])
  | long {p n k} : p ≠ [] → 61 ∉ p → Names L p n k → k ≠ .yes → Spell shorts L [.str (45 :: 45 :: p)] [.opt (cs "--" ++ n) (.str [])]
  | longEq {p n k v} : p ≠ [] → 61 ∉ p → Names L p n k → k ≠ .no →
      Spell shorts L [.str (45 :: 45 :: (p ++ 61 :: v))] [.opt (cs "--" ++ n) (.str v)]
  | longNext {p n v} : p ≠ [] → 61 ∉ p → Names L p n .yes → Spell shorts L [.str (45 :: 45 :: p), .str v] [.opt (cs "--" ++ n) (.str v)]

theorem flags_then {shorts : PStr} : ∀ {l : PStr} {opts : List (Got ω)} {text : PStr} {args : List (Item ω)} {r : Res ω},
    (∀ d ∈ l, Kind shorts d .no) → Shorts1 shorts (opts ++ flagOpts l) text args r → Shorts1 shorts opts (l ++ text) args r
  | [], opts, text, args, r, _, h => by simpa [flagOpts] using h
  | c :: l, opts, text, args, r, hl, h =>
    .flag (hl c (by simp)) (flags_then (fun d hd => hl d (by simp [hd])) (by simpa [flagOpts] using h))

theorem spell_word {shorts : PStr} {L : List (PStr × HasArg)} (hL : Decls L) {ws : List (Item ω)} {got : List (Got ω)}
    (h : Spell shorts L ws got) (opts : List (Got ω)) (tail : List (Item ω)) :
    ∃ a more, ws = .str a :: more ∧ Word B shorts (longsOf L) opts a (more ++ tail) (.ok (opts ++ got, tail)) := by
  have front : ∀ {l : PStr} {c v} {args : List (Item ω)} {r}, (l ++ [c]).head? ≠ some 45 → Shorts1 shorts opts (l ++ c :: v) args r →
      Word B shorts (longsOf L) opts (45 :: (l ++ c :: v)) args r := by
    intro l c v args r h1 h2
    cases l with
    | nil => exact .short (by simpa using h1) h2
    | cons d l => exact .short (by simpa using h1) h2
  have name : ∀ {p n k}, 61 ∉ p → Names L p n k → LongHasIs B p (longsOf L) (.ok (k, n)) := fun h1 h2 =>
    (longHas_iff ..).2 (((longHas_names B hL h1).1 _ _).2 h2).symm
  cases h with
  | @flags c l h1 h2 =>
    refine ⟨_, _, rfl, .short h1 ?_⟩
    have := flags_then (opts := opts) (args := tail) h2 .done
    simpa using this
  | attached h1 h2 h3 h4 h5 => exact ⟨_, _, rfl, front h1 (flags_then h2 (by rw [← List.append_assoc]; exact .here h3 h4 h5))⟩
  | separate h1 h2 h3 => exact ⟨_, _, rfl, front h1 (flags_then h2 (by rw [← List.append_assoc]; exact .next h3))⟩
  | without h1 h2 h3 => exact ⟨_, _, rfl, front h1 (flags_then h2 (by rw [← List.append_assoc]; exact .absent h3))⟩
  | @long p n k h1 h2 h3 h4 =>
    refine ⟨_, _, rfl, .long h1 ?_⟩
    cases k with
    | no => exact .flag h2 (name h2 h3)
    | yes => exact absurd rfl h4
    | maybe => exact .absent h2 (name h2 h3)
  | longEq h1 h2 h3 h4 => exact ⟨_, _, rfl, .long (by simp) (.here h2 (name h2 h3) h4)⟩
  | longNext h1 h2 h3 => exact ⟨_, _, rfl, .long h1 (.next h2 (name h2 h3) (.str _))⟩

/-- The end of the options: `--`, which is dropped, or the first item that is no option, or nothing. -/
def Ends (tail rest : List (Item ω)) : Prop :=
  tail = .str [45, 45] :: rest ∨ tail = rest ∧ (rest = [] ∨ ∃ a l, rest = .str a :: l ∧ Plain a)

end

/-- `getopt` reads the documented syntax: options written as `Spell` allows, in any number and mixture, come back in their order with their full
names and arguments, and the items after them are returned. `longopts` holds the declared options, with different names without `=`. -/
def ReadsSyntax : Prop := ∀ (ω : Type) (B : Behave ω) (shorts : PStr) (L : List (PStr × HasArg)), Decls L →
  ∀ (groups : List (List (Item ω) × List (Got ω))), (∀ g ∈ groups, Spell shorts L g.1 g.2) → ∀ tail rest, Ends tail rest →
    getopt B (groups.flatMap (·.1) ++ tail) shorts (.many (.ok (longsOf L))) = .ok (groups.flatMap (·.2), rest)

theorem readsSyntax_proven : ReadsSyntax := by
  intro ω B shorts L hL groups hg tail rest he
  refine ((getopt_iff B _ _ _ _).1 (.scan (.many _) ?_)).symm
  have key : ∀ (groups : List (List (Item ω) × List (Got ω))), (∀ g ∈ groups, Spell shorts L g.1 g.2) → ∀ opts,
      Scan B shorts (longsOf L) opts (groups.flatMap (·.1) ++ tail) (.ok (opts ++ groups.flatMap (·.2), rest)) := by
    intro groups
    induction groups with
    | nil =>
      intro _ opts
      simp only [List.flatMap_nil, List.nil_append, List.append_nil]
      rcases he with rfl | ⟨rfl, rfl | ⟨a, l, rfl, hp⟩⟩
      · exact .dashes
      · exact .nil
      · exact .plain hp
    | cons g groups ih =>
      intro hg opts
      obtain ⟨a, more, h1, h2⟩ := spell_word B hL (hg g (by simp)) opts (groups.flatMap (·.1) ++ tail)
      have := ih (fun g hg' => hg g (by simp [hg'])) (opts ++ g.2)
      simp only [List.flatMap_cons, h1, List.cons_append, List.append_assoc] at this h2 ⊢
      exact .word h2 this
  simpa using key groups hg []

/-- `gnu_getopt` reads the same syntax with items between the options that are none: these come back in their order, before those after `--`.
`shortopts` has no `+` or `-` at the front and `POSIXLY_CORRECT` is not set. A piece is an option group or such an item. -/
def GnuReadsSyntax : Prop := ∀ (ω : Type) (B : Behave ω) (shorts : PStr) (L : List (PStr × HasArg)), Decls L →
  shorts.head? ≠ some 45 → shorts.head? ≠ some 43 →
  ∀ (pieces : List ((List (Item ω) × List (Got ω)) ⊕ PStr)), (∀ g, .inl g ∈ pieces → Spell shorts L g.1 g.2) → (∀ a, .inr a ∈ pieces → Plain a) →
    ∀ tail rest, tail = .str [45, 45] :: rest ∨ tail = [] ∧ rest = [] →
    gnuGetopt B false (pieces.flatMap (·.elim (·.1) (fun a => [.str a])) ++ tail) shorts (.many (.ok (longsOf L))) =
      .ok (pieces.flatMap (·.elim (·.2) (fun _ => [])), pieces.flatMap (·.elim (fun _ => []) (fun a => [.str a])) ++ rest)

theorem gnuReadsSyntax_proven : GnuReadsSyntax := by
  intro ω B shorts L hL h1 h2 pieces hg hp tail rest he
  refine ((gnuGetopt_iff B _ _ _ _ _).1 (.scan (.many _) (.mixed h1 h2 rfl) ?_)).symm
  have key : ∀ (pieces : List ((List (Item ω) × List (Got ω)) ⊕ PStr)), (∀ g, .inl g ∈ pieces → Spell shorts L g.1 g.2) →
      (∀ a, .inr a ∈ pieces → Plain a) → ∀ opts prog,
      Gnu B .mixed shorts (longsOf L) opts prog (pieces.flatMap (·.elim (·.1) (fun a => [.str a])) ++ tail)
        (.ok (opts ++ pieces.flatMap (·.elim (·.2) (fun _ => [])), prog ++ (pieces.flatMap (·.elim (fun _ => []) (fun a => [.str a])) ++ rest))) := by
    intro pieces
    induction pieces with
    | nil =>
      intro _ _ opts prog
      simp only [List.flatMap_nil, List.nil_append, List.append_nil]
      rcases he with rfl | ⟨rfl, rfl⟩
      · exact .dashes
      · rw [List.append_nil]; exact .nil
    | cons g pieces ih =>
      intro hg hp opts prog
      have ih := ih (fun g h => hg g (by simp [h])) (fun a h => hp a (by simp [h]))
      cases g with
      | inl g =>
        obtain ⟨a, more, h1, h2⟩ := spell_word B hL (hg g (by simp)) opts (pieces.flatMap (·.elim (·.1) (fun a => [.str a])) ++ tail)
        have := ih (opts ++ g.2) prog
        simp only [List.flatMap_cons, Sum.elim_inl, h1, List.cons_append, List.append_assoc, List.nil_append] at this h2 ⊢
        exact .word (.inl (by simp)) h2 this
      | inr a =>
        have := ih opts (prog ++ [.str a])
        simp only [List.flatMap_cons, Sum.elim_inr, List.cons_append, List.append_assoc, List.nil_append] at this ⊢
        exact .pass (by simp) (hp a (by simp)) this
  simpa using key pieces hg hp [] []

/-- The abbreviation rule of the documentation, for `long_has_args`. -/
def Abbreviations : Prop := ∀ (ω : Type) (B : Behave ω) (L : List (PStr × HasArg)), Decls L → ∀ p : PStr, 61 ∉ p →
  (∀ n k, longHas B p (longsOf L) = .ok (k, n) ↔ Names L p n k) ∧
  (longHas B p (longsOf L) = .error (notRecognized p) ↔ ∀ d ∈ L, ¬ p <+: d.1)
theorem abbreviations_proven : Abbreviations := fun _ B _ hL _ hp => longHas_names B hL hp

/-! ### `getopt` and the modes of `gnu_getopt` -/

/-- A `+` at the front of `shortopts`, or `POSIXLY_CORRECT` without a sign there, makes `gnu_getopt` the function `getopt`, for the rest of
`shortopts`. Items that are no strings must behave alike under the two tests; there is nothing to ask if all are strings. -/
def PosixIsGetopt : Prop := ∀ (ω : Type) (B : Behave ω), (∀ w, B.starts w = B.slices w) → ∀ (args : List (Item ω)) (shorts : PStr) (longs : Longs ω),
  (∀ posix, gnuGetopt B posix args (cs "+" ++ shorts) longs = getopt B args shorts longs) ∧
  (shorts.head? ≠ some 45 → shorts.head? ≠ some 43 → gnuGetopt B true args shorts longs = getopt B args shorts longs)

theorem first_loop {ω : Type} (B : Behave ω) (hB : ∀ w, B.starts w = B.slices w) (shorts : PStr) (longs : List (Item ω)) :
    ∀ (n : Nat) (opts : List (Got ω)) (args : List (Item ω)), gnuLoop B .first shorts longs n opts [] args = loop B shorts longs n opts args
  | 0, _, _ => rfl
  | n + 1, opts, [] => rfl
  | n + 1, opts, .obj w :: rest => by
    rw [gnuLoop, loop, hB]; cases B.slices w <;> simp
  | n + 1, opts, .str a :: rest => by
    by_cases hp : Plain a
    · obtain ⟨p1, p2, p3⟩ := plain_not hp
      rw [gnuLoop, loop, ite_eq_right p1, ite_eq_right p2, ite_eq_right p3, ite_eq_right p3, ite_eq_left rfl]; rfl
    by_cases hd : a = [45, 45]
    · subst hd; simp [gnuLoop, loop]
    · rw [gnuLoop_word B _ _ _ _ _ _ _ hp hd, loop, ite_eq_left (opt_not hp), ite_eq_right hd]
      have : flush .first opts [] = (opts, []) := by simp [flush]
      rw [this]
      change _ = match readWord B shorts longs opts a rest with | .error e => (.error e : Res ω) | .ok (opts, args) => loop B shorts longs n opts args
      rcases readWord B shorts longs opts a rest with e | ⟨o, x⟩
      · rfl
      · exact first_loop B hB shorts longs n o x

theorem posixIsGetopt_proven : PosixIsGetopt := by
  intro ω B hB args shorts longs
  have h : ∀ posix s, modeOf posix s = (shorts, .first) → gnuGetopt B posix args s longs = getopt B args shorts longs := by
    intro posix s hm
    rw [gnuGetopt, getopt, hm]
    cases longs.list with
    | error e => rfl
    | ok l => exact first_loop B hB _ _ _ _ _
  exact ⟨fun posix => h _ _ rfl, fun h1 h2 => h _ _ ((mode_iff ..).1 (.env h1 h2 rfl)).symm⟩

/-- The options of `opts`, and the items in its `(None, args)`. -/
def onlyOpts {ω : Type} (opts : List (Got ω)) : List (Got ω) := opts.filter fun | .opt .. => true | .args _ => false
def onlyArgs {ω : Type} (opts : List (Got ω)) : List (Item ω) := opts.flatMap fun | .opt .. => [] | .args l => l

/-- A `-` at the front only changes where the other items are put: without the `(None, args)` items the options are those of the default mode,
and those items, joined, with the rest are its arguments. The same exceptions are raised. -/
def OrderIsMixed : Prop := ∀ (ω : Type) (B : Behave ω) (args : List (Item ω)) (shorts : PStr) (longs : Longs ω) (posix : Bool),
  shorts.head? ≠ some 45 → shorts.head? ≠ some 43 →
  gnuGetopt B false args shorts longs =
    (gnuGetopt B posix args (cs "-" ++ shorts) longs).map fun r => (onlyOpts r.1, onlyArgs r.1 ++ r.2)

section
variable {ω : Type} (B : Behave ω)

def pairs (l : List (PStr × Item ω)) : List (Got ω) := l.map fun p => .opt p.1 p.2

theorem append_delta (n : PStr) (a : Item ω) (args : List (Item ω)) : ∃ r : Except Err (List (PStr × Item ω) × List (Item ω)),
    ∀ opts, append B opts n a args = r.map fun x => (opts ++ pairs x.1, x.2) := by
  cases a with
  | str s => exact ⟨.ok ([(_, _)], _), fun opts => rfl⟩
  | obj w =>
    cases h : B.truth w with
    | error e => exact ⟨.error (.py e), fun opts => by simp only [append, h]; rfl⟩
    | ok b => exact ⟨.ok ([(_, _)], _), fun opts => by simp only [append, h]; rfl⟩

theorem doShorts_delta (shorts : PStr) (args : List (Item ω)) : ∀ text, ∃ r : Except Err (List (PStr × Item ω) × List (Item ω)),
    ∀ opts, doShorts shorts opts text args = r.map fun x => (opts ++ pairs x.1, x.2)
  | [] => ⟨.ok ([], args), fun opts => by simp [doShorts, pairs, Except.map]⟩
  | c :: text => by
    obtain ⟨r, hr⟩ := doShorts_delta shorts args text
    rcases hk : shortHas c shorts with e | k
    · exact ⟨.error e, fun _ => by simp only [doShorts, hk]; rfl⟩
    have last : ∀ k, k ≠ .no → ∃ r : Except Err (List (PStr × Item ω) × List (Item ω)), ∀ opts : List (Got ω),
        (doShorts shorts opts (c :: text) args = r.map fun x => (opts ++ pairs x.1, x.2)) ∨ shortHas c shorts ≠ .ok k := by
      intro k hk
      by_cases h : text = [] ∧ k ≠ .maybe
      · cases args with
        | nil => exact ⟨.error (requires1 c), fun _ => by
            by_cases h' : shortHas c shorts = .ok k
            · left; cases k <;> simp_all [doShorts, Except.map]
            · exact .inr h'⟩
        | cons a args => exact ⟨.ok ([([45, c], a)], args), fun _ => by
            by_cases h' : shortHas c shorts = .ok k
            · left; cases k <;> simp_all [doShorts, Except.map, pairs]
            · exact .inr h'⟩
      · exact ⟨.ok ([([45, c], .str text)], args), fun _ => by
            by_cases h' : shortHas c shorts = .ok k
            · left; cases k <;> simp_all [doShorts, Except.map, pairs]
            · exact .inr h'⟩
    cases k with
    | no =>
      refine ⟨r.map fun x => (([45, c], .str []) :: x.1, x.2), fun opts => ?_⟩
      simp only [doShorts, hk]
      rw [hr]
      cases r <;> simp [Except.map, pairs]
    | yes => obtain ⟨r, h⟩ := last .yes (by simp); exact ⟨r, fun o => (h o).resolve_right fun h => h hk⟩
    | maybe => obtain ⟨r, h⟩ := last .maybe (by simp); exact ⟨r, fun o => (h o).resolve_right fun h => h hk⟩

theorem readWord_delta (shorts : PStr) (longs : List (Item ω)) (a : PStr) (rest : List (Item ω)) :
    ∃ r : Except Err (List (PStr × Item ω) × List (Item ω)), ∀ opts, readWord B shorts longs opts a rest = r.map fun x => (opts ++ pairs x.1, x.2) := by
  unfold readWord
  by_cases h : a.take 2 = [45, 45]
  · simp only [ite_eq_left h, doLongs]
    rcases longHas B (beforeEq (a.drop 2)) longs with e | ⟨k, n⟩
    · exact ⟨.error e, fun _ => rfl⟩
    dsimp only
    split
    · split
      · split
        · exact ⟨.error _, fun _ => rfl⟩
        · exact append_delta B _ _ _
      · exact append_delta B _ _ _
    · split
      · exact ⟨.error _, fun _ => rfl⟩
      · exact append_delta B _ _ _
  · simp only [ite_eq_right h]; exact doShorts_delta shorts rest _

theorem only_pairs (o : List (Got ω)) (l : List (PStr × Item ω)) : onlyOpts (o ++ pairs l) = onlyOpts o ++ pairs l ∧ onlyArgs (o ++ pairs l) = onlyArgs o := by
  have h1 : onlyOpts (pairs l) = pairs l := by unfold onlyOpts pairs; rw [List.filter_eq_self]; intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl
  have h2 : onlyArgs (pairs l) = [] := by unfold onlyArgs pairs; rw [List.flatMap_eq_nil_iff]; intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl
  refine ⟨?_, ?_⟩
  · unfold onlyOpts at *; rw [List.filter_append, h1]
  · unfold onlyArgs at *; rw [List.flatMap_append, h2, List.append_nil]

theorem order_loop (shorts : PStr) (longs : List (Item ω)) : ∀ (n : Nat) (opts : List (Got ω)) (prog args : List (Item ω)),
    gnuLoop B .mixed shorts longs n (onlyOpts opts) (onlyArgs opts ++ prog) args =
      (gnuLoop B .order shorts longs n opts prog args).map fun r => (onlyOpts r.1, onlyArgs r.1 ++ r.2)
  | 0, _, _, _ => rfl
  | n + 1, opts, prog, [] => rfl
  | n + 1, opts, prog, .obj w :: rest => by
    simp only [gnuLoop]
    cases B.slices w with
    | some e => rfl
    | none => simpa using order_loop shorts longs n opts (prog ++ [.obj w]) rest
  | n + 1, opts, prog, .str a :: rest => by
    by_cases hp : Plain a
    · obtain ⟨p1, p2, p3⟩ := plain_not hp
      rw [gnuLoop, gnuLoop, ite_eq_right p1, ite_eq_right p1, ite_eq_right p2, ite_eq_right p2, ite_eq_right p3, ite_eq_right p3]
      simpa using order_loop shorts longs n opts (prog ++ [.str a]) rest
    by_cases hd : a = [45, 45]
    · subst hd; simp [gnuLoop, Except.map]
    · rw [gnuLoop_word B _ _ _ _ _ _ _ hp hd, gnuLoop_word B _ _ _ _ _ _ _ hp hd]
      obtain ⟨r, hr⟩ := readWord_delta B shorts longs a rest
      have h1 : flush .mixed (onlyOpts opts) (onlyArgs opts ++ prog) = (onlyOpts opts, onlyArgs opts ++ prog) := by simp [flush]
      have h2 : onlyOpts (flush .order opts prog).1 = onlyOpts opts ∧
          onlyArgs (flush .order opts prog).1 ++ (flush .order opts prog).2 = onlyArgs opts ++ prog := by
        by_cases h : prog = []
        · simp [flush, h]
        · simp [flush, h, onlyOpts, onlyArgs]
      rw [h1, hr, hr]
      rcases r with e | ⟨o, x⟩
      · rfl
      · have ih := order_loop shorts longs n ((flush .order opts prog).1 ++ pairs o) (flush .order opts prog).2 x
        rw [(only_pairs _ _).1, (only_pairs _ _).2, h2.1, h2.2] at ih
        exact ih

end

theorem orderIsMixed_proven : OrderIsMixed := by
  intro ω B args shorts longs posix h1 h2
  rw [gnuGetopt, gnuGetopt, ← (mode_iff false shorts shorts .mixed).1 (.mixed h1 h2 rfl)]
  cases longs.list with
  | error e => rfl
  | ok l => exact order_loop B shorts l _ [] [] args

/-! ### The older model -/

/-- `Cli/Getopt.lean`'s `getopt`, which the models of base64's and quopri's `main` use, is this one for strings and no long options: the same
options and rest, and the same text in the error. -/
def Bridge : Prop := ∀ (ω : Type) (B : Behave ω) (args : List PStr) (shorts : PStr),
  match Cli.Getopt.getopt args shorts with
  | .ok (o, a) => getopt B (args.map .str) shorts (.many (.ok [])) = .ok (o.map fun p => .opt p.1 (.str p.2), a.map .str)
  | .error m => ∃ opt, getopt B (args.map .str) shorts (.many (.ok [])) = .error (.getopt m opt)

section
variable {ω : Type} (B : Behave ω)

def ups (o : Cli.Getopt.Opts) : List (Got ω) := o.map fun p => .opt p.1 (.str p.2)
def Same (x : Except PStr (Cli.Getopt.Opts × List PStr)) (y : Res ω) : Prop :=
  match x with
  | .ok (o, a) => y = .ok (ups o, a.map .str)
  | .error m => ∃ opt, y = .error (.getopt m opt)

theorem shorts_same (shorts : PStr) (args : List PStr) : ∀ (text : PStr) (o : Cli.Getopt.Opts),
    Same (ω := ω) (Cli.Getopt.doShorts shorts o text args) (doShorts shorts (ups o) text (args.map .str))
  | [], o => rfl
  | c :: text, o => by
    simp only [doShorts, Cli.Getopt.doShorts, shortHas]
    have up : ∀ n v, (ups o ++ [.opt n (.str v)] : List (Got ω)) = ups (o ++ [(n, v)]) := fun n v => by simp [ups]
    rcases shortHasArg c shorts with _ | k
    · exact ⟨_, rfl⟩
    cases k with
    | no => dsimp only; rw [up]; exact shorts_same shorts args text _
    | yes =>
      dsimp only
      by_cases h : text = []
      · cases args with
        | nil => simp only [h, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]; exact ⟨_, rfl⟩
        | cons a args => simp only [h, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, List.map_cons, up]; rfl
      · simp only [h, false_and, ite_false, up]; rfl
    | maybe => simp only [ne_eq, not_true_eq_false, and_false, ite_false, up]; rfl

theorem loop_same (shorts : PStr) : ∀ (n : Nat) (o : Cli.Getopt.Opts) (args : List PStr), args.length < n →
    Same (ω := ω) (Cli.Getopt.loop shorts n o args) (loop B shorts [] n (ups o) (args.map .str))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, o, [], _ => rfl
  | n + 1, o, a :: rest, hn => by
    simp only [List.length_cons] at hn
    simp only [Cli.Getopt.loop, List.map_cons, loop]
    have e : (a.head? = some 45 ∧ a ≠ [45]) ↔ (a.take 1 = [45] ∧ a ≠ [45]) := by cases a <;> simp
    by_cases hp : a.take 1 = [45] ∧ a ≠ [45]
    · rw [ite_eq_left (e.2 hp), ite_eq_left hp]
      by_cases hd : a = [45, 45]
      · rw [ite_eq_left hd, ite_eq_left hd]; rfl
      rw [ite_eq_right hd, ite_eq_right hd]
      by_cases h2 : a.take 2 = [45, 45]
      · rw [ite_eq_left h2, ite_eq_left h2]; exact ⟨beforeEq (a.drop 2), rfl⟩
      · rw [ite_eq_right h2, ite_eq_right h2]
        have hs := shorts_same (ω := ω) shorts rest (a.drop 1) o
        rcases hc : Cli.Getopt.doShorts shorts o (a.drop 1) rest with m | ⟨o', x⟩ <;> rw [hc] at hs
        · obtain ⟨opt, hs⟩ := hs; rw [hs]; exact ⟨opt, rfl⟩
        · change _ = _ at hs
          have := doShorts_length hs
          simp only [List.length_map] at this
          rw [hs]; exact loop_same shorts n o' x (by omega)
    · rw [ite_eq_right fun h => hp (e.1 h), ite_eq_right hp]; rfl

end

theorem bridge_proven : Bridge := by
  intro ω B args shorts
  have := loop_same B shorts (args.length + 1) [] args (Nat.lt_succ_self _)
  have e : getopt B (args.map .str) shorts (.many (.ok [])) = loop B shorts [] (args.length + 1) (ups []) (args.map .str) := by
    simp [getopt, Longs.list, ups]
  rw [e]; exact this

end PyLean.CoreLibs.GetoptObj
