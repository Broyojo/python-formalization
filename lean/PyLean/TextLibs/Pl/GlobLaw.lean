import PyLean.TextLibs.Pl.GlobTree

/-! What `Path.glob` gives on a tree of files -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.PlGlob

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Fnmatch (Tok tokens)

/-! ### What it says -/
/-- The texts that an expression means -/
def Means (cs : Bool) : List Re → T → Prop
  | [], t => t = []
  | .star :: r, t => ∃ a b, t = a ++ b ∧ 47 ∉ a ∧ Means cs r b
  | .one :: r, t => ∃ a b, t = a ++ b ∧ a ≠ [] ∧ 47 ∉ a ∧ Means cs r b
  | .any :: r, t => ∃ a b, t = a ++ b ∧ Means cs r b
  | .segs :: r, t => Means cs r t ∨ ∃ a b, t = a ++ 47 :: b ∧ a ≠ [] ∧ Means cs r b
  | .qm :: r, t => ∃ c b, t = c :: b ∧ c ≠ 47 ∧ Means cs r b
  | .lit a :: r, t => ∃ c b, t = c :: b ∧ same cs a c = true ∧ Means cs r b
  | .set st :: r, t => ∃ c b, t = c :: b ∧ setHas cs st c = true ∧ Means cs r b
/-- Names are not empty, have no slash, are not . or .., and each is there once. -/
def NamesOk (fs : FS) : Prop := ∀ n l e kids up, fs.node n = .dir l e kids up → (kids.map (·.1)).Nodup ∧ ∀ k ∈ kids, k.1 ≠ [] ∧ 47 ∉ k.1 ∧ k.1 ≠ [46] ∧ k.1 ≠ [46, 46]
/-- No directory is below itself: r is the height of each, below h. Where links are followed, those to directories count too. -/
structure Height (fs : FS) (links : Bool) (r : Nat → Nat) (h : Nat) : Prop where
  bound : ∀ n, r n < h
  dir : ∀ n l e kids up, fs.node n = .dir l e kids up → ∀ k ∈ kids, isDirK (fs.node k.2) = true → r k.2 < r n
  link : links = true → ∀ n l e kids up, fs.node n = .dir l e kids up → ∀ k ∈ kids, ∀ t, fs.node k.2 = .link (some t) → isDirK (fs.node t) = true → r t < r n
/-- Is e a directory to go down into -/
def down (links : Bool) (e : Ent) : Bool := if links then e.dirF else e.dirN
/-- All paths below the directory p, h levels at most, each with whether it is a directory to go down into: first the entries of p in the order of `os.scandir`; then all below the last directory among them, then all below the one before it, and so on. Nothing for a directory that cannot be listed -/
def below (fs : FS) (links : Bool) : Nat → T → List (T × Bool)
  | 0, _ => []
  | h + 1, p => match scandir fs p with
    | none => []
    | some es => (es.map fun e => (e.path, down links e)) ++ (es.filter (down links)).reverse.flatMap fun e => below fs links h (e.path ++ [47])
/-- The paths for the parts of a pattern, from the text p on (known: it is there), in their order. The end: p, if it is there. '..' and the empty part behind a last slash: put behind p. A part without * ? [ is put behind p, and nothing is asked before the end, if case_sensitive was not given. Another part but **: the entries of p whose name it means; if more parts follow, only the directories among them, by links too. ** without following links: p and all directories below it; at the end of the pattern, all paths. With recurse_symlinks, the parts up to the next '..' or last slash are one expression with the **, for the text behind p. -/
def gives (fs : FS) (o : Opts) (h : Nat) (parts : List T) (p : T) (known : Bool) : List T :=
  match parts with
  | [] => if known || lexists fs p then [p] else []
  | c :: rest =>
    if c = [42, 42] then
      let rest1 := rest.dropWhile (· = [42, 42])
      let one := if o.links then rest1.takeWhile (!special ·) else []
      let rest2 := if o.links then rest1.dropWhile (!special ·) else rest1
      have : rest2.length < rest.length + 1 := by
        have a := (List.dropWhile_suffix (p := fun x => decide (x = [42, 42])) (l := rest)).length_le
        refine Nat.lt_succ_of_le (Nat.le_trans ?_ a)
        show (if o.links then _ else _ : List T).length ≤ _
        split
        · exact (List.dropWhile_suffix _).length_le
        · exact Nat.le_refl _
      let ok := fun t => one = [] || rmatch o.cs (translate ([42, 42] :: one)) t
      (if ok [] then gives fs o h rest2 p known else []) ++
        (below fs o.links h p).flatMap fun q => if (q.2 || rest2 = []) && ok (q.1.drop p.length) then (if rest2 = [] then [q.1] else gives fs o h rest2 (q.1 ++ [47]) true) else []
    else if special c then gives fs o h rest (p ++ c ++ slash rest) known
    else if !o.pedantic && !magic c then gives fs o h rest (p ++ c ++ slash rest) false
    else ((scandir fs p).getD []).flatMap fun e => if (c = [42] || rmatch o.cs (translate [c]) e.name) && (rest = [] || e.dirF) then (if rest = [] then [e.path] else gives fs o h rest (e.path ++ [47]) true) else []
termination_by parts.length
/-- The text of the path that is given for p: without the ./ in front for the path '.'; without the last slash for a pattern that ends in a slash, and for one that ends in ** too, unless p is the anchor; and '.' for nothing -/
def shown (root : T) (last : Option T) (p : T) : T :=
  let p := if root = [46] then p.drop 2 else p
  let p := if last = some [] then p.dropLast else if last = some [42, 42] then cutSlash (anchorLen root) p else p
  if p = [] then [46] else p
def optsOf (case_ : Option Bool) (links : Bool) : Opts := ⟨case_.getD true, case_.isSome, links⟩
abbrev GlobFn := Nat → FS → T → T → Option Bool → Bool → Except Exc (Option (List T))
/-- A pattern with a slash in front: NotImplementedError. One without parts, where '.' and nothing are none: ValueError. Else the paths, once the bound of the loops is high enough. -/
def GlobLaw (f : GlobFn) : Prop := ∀ fs root pat case_ links r h, NamesOk fs → Height fs links r h →
  (pat.head? = some 47 → ∀ n, f n fs root pat case_ links = .error ("NotImplementedError", cs "Non-relative patterns are unsupported")) ∧
  (pat.head? ≠ some 47 → partsOf pat = [] → ∀ n, f n fs root pat case_ links = .error ("ValueError", cs "Unacceptable pattern: " ++ UnicodeObj.unicodeRepr pat)) ∧
  (pat.head? ≠ some 47 → partsOf pat ≠ [] → ∃ N, ∀ n ≥ N, f n fs root pat case_ links =
    let parts := partsOf pat ++ if pat.getLast? = some 47 then [[]] else []
    .ok (some ((gives fs (optsOf case_ links) h parts (joinPF root []) false).map (shown root parts.getLast?))))
/-- `rmatch` decides `Means`. -/
def MatchLaw (m : Bool → List Re → T → Bool) : Prop := ∀ cs r t, m cs r t = true ↔ Means cs r t

/-! ### Proof: the matcher -/
theorem split_any {P : T → T → Bool} (t : T) : ((List.range (t.length + 1)).any fun i => P (t.take i) (t.drop i)) = true ↔ ∃ a b, t = a ++ b ∧ P a b = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨_, _, (List.take_append_drop i t).symm, h⟩
  · rintro ⟨a, b, rfl, h⟩; exact ⟨a.length, by simp; omega, by simpa using h⟩
theorem matchLaw_proven : MatchLaw rmatch := by
  intro cs r
  induction r with
  | nil => intro t; simp [rmatch, Means, List.isEmpty_iff]
  | cons x r ih =>
    intro t
    cases x with
    | star =>
      rw [rmatch, split_any (P := fun a b => !a.contains 47 && rmatch cs r b)]
      simp [Means, ih]
    | one =>
      have e : (rmatch cs (.one :: r) t) = (List.range (t.length + 1)).any fun i => !(t.take i).isEmpty && !(t.take i).contains 47 && rmatch cs r (t.drop i) := by
        rw [rmatch, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩ <;> cases i <;> cases t <;> simp_all
      rw [e, split_any (P := fun a b => !a.isEmpty && !a.contains 47 && rmatch cs r b)]
      simp [Means, ih, and_assoc]
    | any => rw [rmatch, split_any (P := fun _ b => rmatch cs r b)]; simp [Means, ih]
    | segs =>
      rw [rmatch, Bool.or_eq_true, ih, Means, List.any_eq_true]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨i, hi, h⟩
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ih] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨hl, h2⟩ := List.getElem?_eq_some_iff.1 h2
        refine ⟨t.take i, t.drop (i + 1), ?_, ?_, h3⟩
        · rw [← h2, List.getElem_cons_drop, List.take_append_drop]
        · intro e; have := congrArg List.length e; rw [List.length_take_of_le (Nat.le_of_lt hl)] at this; exact h1 this
      · rintro ⟨a, b, rfl, h1, h2⟩
        refine ⟨a.length, by simp, ?_⟩
        have : a.length ≠ 0 := by simpa using h1
        simp [ih, h2, this]
    | _ => cases t with
      | nil => simp [rmatch, Means]
      | cons c t =>
        simp only [rmatch, Means, Bool.and_eq_true, ih, bne_iff_ne, List.cons.injEq]
        exact ⟨fun h => ⟨c, t, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => h⟩

/-! ### Names and texts -/
theorem segs_ne (t : T) : segs t ≠ [] := by
  cases t with
  | nil => simp [segs]
  | cons c t => rw [segs]; split; simp; split <;> simp
theorem segs_app (a b : T) : segs (a ++ 47 :: b) = segs a ++ segs b := by
  induction a with
  | nil => simp [segs]
  | cons c a ih =>
    rw [List.cons_append, segs, segs, ih]
    by_cases h : c = 47
    · simp [h]
    · simp only [h, if_false]
      cases e : segs a with
      | nil => exact absurd e (segs_ne a)
      | cons s l => rfl
theorem segs_name {n : T} (h : 47 ∉ n) : segs n = [n] := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    simp only [List.mem_cons, not_or] at h
    rw [segs, if_neg (Ne.symm h.1), ih h.2]
theorem comps_app (a b : T) : comps (a ++ 47 :: b) = comps a ++ comps b := by simp [comps, segs_app]
theorem comps_name {n : T} (h : 47 ∉ n) (e : n ≠ []) : comps n = [n] := by simp [comps, segs_name h, e]
theorem comps_nil : comps [] = [] := by simp [comps, segs]
theorem comps_ne {p : T} (h : p ≠ []) (e : p.getLast? ≠ some 47) : comps p ≠ [] := by
  induction p with
  | nil => exact absurd rfl h
  | cons c t ih =>
    by_cases hc : c = 47
    · subst hc
      have ht : t ≠ [] := by rintro rfl; simp at e
      have := ih ht (by rwa [List.getLast?_cons_of_ne_nil ht] at e)
      show (List.filter _ (segs (47 :: t))) ≠ []
      rw [segs, if_pos rfl]; simpa [comps] using this
    · show (List.filter _ (segs (c :: t))) ≠ []
      rw [segs, if_neg hc]
      cases segs t <;> simp
theorem comps_join {p n : T} (h : 47 ∉ n) (e : n ≠ []) (hp : p ≠ []) : comps (joinPF p n ++ [47]) = comps p ++ [n] := by
  unfold joinPF
  by_cases hl : p.getLast? = some 47
  · obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    have : (a ++ [47] ++ (if a ++ [47] ≠ [] ∧ (a ++ [47]).getLast? ≠ some 47 then [47] else []) ++ n) ++ [47] = a ++ 47 :: (n ++ 47 :: []) := by simp
    rw [this, comps_app, comps_app, comps_name h e, comps_app, comps_nil]; simp
  · rw [if_pos ⟨hp, hl⟩]
    have : p ++ [47] ++ n ++ [47] = p ++ 47 :: (n ++ 47 :: []) := by simp
    rw [this, comps_app, comps_app, comps_name h e, comps_nil]; simp
theorem start_app (fs : FS) {p : T} (h : p ≠ []) (q : T) : start fs (p ++ q) = start fs p := by
  cases p with | nil => exact absurd rfl h | cons => rfl

/-! ### The directory that a text leads to -/
def guard (fs : FS) (n : Nat) : Option Nat := if isDirK (fs.node n) then some n else none
theorem through_snoc (fs s l c) : through fs s (l ++ [c]) = (through fs s l).bind fun d => (comp fs d c).bind (follow fs) := by simp [through, List.foldlM_append]
theorem follow_dir {fs : FS} {n} (h : isDirK (fs.node n) = true) : follow fs n = some n := by
  unfold follow; cases e : fs.node n <;> simp_all [isDirK]
theorem dirOf_eq (fs : FS) {p : T} (h : p ≠ []) : dirOf fs p = (through fs (start fs p) (comps p)).bind (guard fs) := by
  unfold dirOf lstat
  rw [if_neg h]; dsimp only
  by_cases hl : p.getLast? = some 47
  · rw [if_pos hl]
    cases through fs (start fs p) (comps p) with
    | none => rfl
    | some n =>
      simp only [Option.bind_some, guard]
      by_cases hn : isDirK (fs.node n) = true
      · simp [hn, follow_dir hn]
      · simp [hn]
  · rw [if_neg hl]
    have := comps_ne h hl
    obtain ⟨l, c, e⟩ : ∃ l c, comps p = l ++ [c] := ⟨_, _, (List.dropLast_concat_getLast this).symm⟩
    rw [e]; simp only [List.getLast?_concat, List.dropLast_concat, through_snoc, Option.bind_assoc]; rfl
theorem joinPF_ne {p n : T} (e : n ≠ []) : joinPF p n ≠ [] := by unfold joinPF; simp [e]
theorem joinPF_last {p n : T} (h : 47 ∉ n) (e : n ≠ []) : (joinPF p n).getLast? ≠ some 47 := by
  unfold joinPF; rw [List.getLast?_append]
  cases hn : n.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hn) e
  | some c => simp only [Option.some_or, ne_eq, Option.some.injEq]; rintro rfl; exact h (List.mem_of_getLast? hn)
theorem dirOf_slash (fs : FS) {q : T} (h : q ≠ []) : dirOf fs (q ++ [47]) = dirOf fs q := by
  rw [dirOf_eq fs h, dirOf_eq fs (by simp), start_app fs h]
  have : comps (q ++ [47]) = comps q := by rw [show q ++ [47] = q ++ 47 :: [] from rfl, comps_app, comps_nil, List.append_nil]
  rw [this]
theorem scandir_slash (fs : FS) {q : T} (h : q ≠ []) (hl : q.getLast? ≠ some 47) : scandir fs (q ++ [47]) = scandir fs q := by
  unfold scandir; rw [dirOf_slash fs h]
  have : ∀ n, joinPF (q ++ [47]) n = joinPF q n := fun n => by unfold joinPF; simp [h, hl]
  simp only [this]
theorem lookup_mem {l : List (T × Nat)} {a : T} {b : Nat} (n : (l.map (·.1)).Nodup) (h : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    simp only [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 h with e | e
    · cases e; simp [List.lookup]
    · have : a ≠ c := by rintro rfl; exact n.1 (List.mem_map.2 ⟨_, e, rfl⟩)
      have : (a == c) = false := by simpa using this
      simp only [List.lookup, this]; exact ih n.2 e
/-- No directory to go down into is found more than h levels below p. -/
def Deep (fs : FS) (links : Bool) : Nat → T → Prop
  | 0, p => scandir fs p = none
  | h + 1, p => ∀ es, scandir fs p = some es → ∀ e ∈ es, down links e = true → Deep fs links h (e.path ++ [47])
theorem scandir_some {fs : FS} {p : T} {es} (h : scandir fs p = some es) : ∃ d en kids up, dirOf fs p = some d ∧ fs.node d = .dir true en kids up ∧ es = kids.map fun k => ⟨k.1, joinPF p k.1, isDirF fs en k.2, isDirK (fs.node k.2)⟩ := by
  unfold scandir at h
  cases hd : dirOf fs p with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; simp only [Option.bind_some] at h
    split at h
    · next e => cases h; exact ⟨d, _, _, _, rfl, e, rfl⟩
    · cases h
theorem dirOf_ne {fs : FS} {p : T} {d} (h : dirOf fs p = some d) : p ≠ [] := by rintro rfl; simp [dirOf, lstat] at h
theorem entry_ok {fs : FS} (ok : NamesOk fs) {p : T} {es} (h : scandir fs p = some es) {e} (he : e ∈ es) : e.path ≠ [] ∧ e.path.getLast? ≠ some 47 := by
  obtain ⟨d, en, kids, up, _, h2, rfl⟩ := scandir_some h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  have := (ok _ _ _ _ _ h2).2 k hk
  exact ⟨joinPF_ne this.1, joinPF_last this.2.1 this.1⟩
theorem deep_of {fs : FS} {links r H} (ok : NamesOk fs) (R : Height fs links r H) : ∀ h p, (∀ d, dirOf fs p = some d → r d < h) → Deep fs links h p
  | 0, p, a => by
    show scandir fs p = none
    cases e : scandir fs p with
    | none => rfl
    | some es => obtain ⟨d, _, _, _, h1, _⟩ := scandir_some e; exact absurd (a d h1) (Nat.not_lt_zero _)
  | h + 1, p, a => by
    intro es hs e he hd
    obtain ⟨d, en, kids, up, h1, h2, rfl⟩ := scandir_some hs
    obtain ⟨⟨nm, k⟩, hk, rfl⟩ := List.mem_map.1 he
    have q := ok _ _ _ _ _ h2
    have n := q.2 _ hk
    refine deep_of ok R h _ fun t ht => Nat.lt_of_lt_of_le ?_ (Nat.lt_succ_iff.1 (a d h1))
    have hp := dirOf_ne h1
    rw [dirOf_eq fs (by simp)] at ht
    dsimp only at ht n
    rw [comps_join n.2.1 n.1 hp, start_app fs (joinPF_ne n.1)] at ht
    have hs : start fs (joinPF p nm) = start fs p := by unfold joinPF; rw [List.append_assoc, start_app fs hp]
    rw [hs, through_snoc] at ht
    rw [dirOf_eq fs hp] at h1
    cases ht1 : through fs (start fs p) (comps p) with
    | none => rw [ht1] at h1; cases h1
    | some x =>
      rw [ht1] at h1 ht
      have hx : x = d := by simp only [Option.bind_some, guard] at h1; split at h1 <;> simp_all
      subst hx
      simp only [Option.bind_some, comp, h2] at ht
      cases en with
      | false => simp at ht
      | true =>
        simp only [if_neg n.2.2.1, if_neg n.2.2.2, lookup_mem q.1 hk, Option.bind_some] at ht
        cases hf : follow fs k with
        | none => rw [hf] at ht; cases ht
        | some y =>
          rw [hf] at ht
          simp only [Option.bind_some, guard] at ht
          split at ht
          · next hy =>
            cases ht
            unfold follow at hf
            split at hf
            · next hl =>
              subst hf
              cases links with
              | false => simp [down, isDirK, hl] at hd
              | true => exact R.link rfl _ _ _ _ _ h2 _ hk _ hl hy
            · cases hf; exact R.dir _ _ _ _ _ h2 _ hk hy
          · cases ht

/-! ### The loops give an end -/
/-- F gives a, once its bound is high enough. -/
def Ev (F : Nat → Option α) (a : α) : Prop := ∃ N, ∀ n ≥ N, F n = some a
theorem Ev.pure (a : α) : Ev (fun _ => some a) a := ⟨0, fun _ _ => rfl⟩
theorem Ev.bind {F : Nat → Option α} {G : Nat → α → Option β} {a b} (h : Ev F a) (g : Ev (fun n => G n a) b) : Ev (fun n => (F n).bind (G n)) b := by
  obtain ⟨N, h⟩ := h; obtain ⟨M, g⟩ := g
  exact ⟨max N M, fun n hn => by dsimp only; rw [h n (by omega)]; exact g n (by omega)⟩
theorem Ev.map {F : Nat → Option α} {a} (f : α → β) (h : Ev F a) : Ev (fun n => (F n).map f) (f a) := by
  obtain ⟨N, h⟩ := h; exact ⟨N, fun n hn => by dsimp only; rw [h n hn]; rfl⟩
theorem Ev.of_eq {F G : Nat → Option α} {a b} (h : Ev F a) (e : ∀ n, G n = F n) (e' : b = a) : Ev G b := by
  obtain ⟨N, h⟩ := h; exact ⟨N, fun n hn => by rw [e, e', h n hn]⟩
theorem each_ev {F : Nat → α → Option (List T)} {g : α → List T} : ∀ l : List α, (∀ a ∈ l, Ev (fun n => F n a) (g a)) → Ev (fun n => each (F n) l) (l.flatMap g)
  | [], _ => Ev.pure _
  | a :: l, h => (h a (List.mem_cons_self ..)).bind (G := fun n x => (each (F n) l).map (x ++ ·)) ((each_ev l fun b hb => h b (List.mem_cons_of_mem _ hb)).map _)
section
variable {fs : FS} {links dirOnly : Bool} {ok : T → Bool} {next : Nat → T → Bool → Option (List T)} {G : T → List T} {pos : Nat}
/-- What one path below gives -/
def emit (dirOnly : Bool) (ok : T → Bool) (G : T → List T) (pos : Nat) (q : T × Bool) : List T := if (q.2 || !dirOnly) && ok (q.1.drop pos) then (if dirOnly then G (q.1 ++ [47]) else [q.1]) else []
def pushOf (dirOnly : Bool) (e : Ent) : T := if dirOnly then e.path ++ [47] else e.path
theorem step_ev (H : ∀ p, Ev (fun n => next n p true) (G p)) (es : List Ent) : ∀ st : List T,
    Ev (fun n => stepF links dirOnly ok (next n) pos es st) (es.flatMap (fun e => emit dirOnly ok G pos (e.path, down links e)), ((es.filter (down links)).map (pushOf dirOnly)).reverse ++ st) := by
  induction es with
  | nil => intro st; exact Ev.pure _
  | cons e es ih =>
    intro st
    have o : Ev (fun n => if ok (e.path.drop pos) = true then (if dirOnly = true then next n (e.path ++ [47]) true else some [e.path]) else some []) (if ok (e.path.drop pos) = true then (if dirOnly = true then G (e.path ++ [47]) else [e.path]) else []) := by
      by_cases a : ok (e.path.drop pos) = true
      · by_cases b : dirOnly = true
        · simp only [a, b, if_true]; exact H _
        · simp only [a, b, if_true]; exact Ev.pure _
      · simp only [a]; exact Ev.pure _
    by_cases hd : down links e = true
    · have d' : (if links = true then e.dirF else e.dirN) = true := hd
      refine (o.bind (G := fun n x => (stepF links dirOnly ok (next n) pos es (pushOf dirOnly e :: st)).map fun y => (x ++ y.1, y.2)) ((ih (pushOf dirOnly e :: st)).map _)).of_eq (fun n => ?_) ?_
      · rw [stepF]; simp only [d', Bool.true_or, if_true]
        cases dirOnly <;> rfl
      · simp [emit, hd, List.filter_cons]
    · have hd : down links e = false := by simpa using hd
      have d' : (if links = true then e.dirF else e.dirN) = false := hd
      by_cases hq : dirOnly = true
      · refine (ih st).of_eq (fun n => ?_) ?_
        · rw [stepF]; simp [d', hq]
        · simp [emit, hd, hq, List.filter_cons]
      · refine (o.bind (G := fun n x => (stepF links dirOnly ok (next n) pos es st).map fun y => (x ++ y.1, y.2)) ((ih st).map _)).of_eq (fun n => ?_) ?_
        · rw [stepF]; simp [d', hq]
        · simp [emit, hd, hq, List.filter_cons]
/-- p on the stack gives out, whatever is below it on the stack. -/
def Pops (fs : FS) (links dirOnly : Bool) (ok : T → Bool) (next : Nat → T → Bool → Option (List T)) (pos : Nat) (ps : List T) (out : List T) : Prop :=
  ∃ N k, ∀ n ≥ N, ∀ m st, stackF fs links dirOnly ok (next n) pos (m + k) (ps ++ st) = (stackF fs links dirOnly ok (next n) pos m st).map (out ++ ·)
theorem pops_all {out : T → List T} : ∀ ps : List T, (∀ p ∈ ps, Pops fs links dirOnly ok next pos [p] (out p)) → Pops fs links dirOnly ok next pos ps (ps.flatMap out)
  | [], _ => ⟨0, 0, fun n _ m st => by simp⟩
  | p :: ps, h => by
    obtain ⟨N, k, a⟩ := h p (List.mem_cons_self ..)
    obtain ⟨M, j, b⟩ := pops_all ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨max N M, j + k, fun n hn m st => ?_⟩
    have a := a n (by omega) (m + j) (ps ++ st)
    rw [List.cons_append, ← Nat.add_assoc]
    rw [List.cons_append, List.nil_append] at a
    rw [a, b n (by omega) m st, Option.map_map]; simp [Function.comp_def]
theorem flatMap_congr' {α β : Type _} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..), flatMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem below_slash {q : T} (h : q ≠ []) (hl : q.getLast? ≠ some 47) : ∀ n, below fs links n (q ++ [47]) = below fs links n q
  | 0 => rfl
  | n + 1 => by simp only [below, scandir_slash fs h hl]
theorem deep_slash {q : T} (h : q ≠ []) (hl : q.getLast? ≠ some 47) : ∀ n, Deep fs links n (q ++ [47]) → Deep fs links n q
  | 0, a => by simpa only [Deep, scandir_slash fs h hl] using a
  | n + 1, a => by simpa only [Deep, scandir_slash fs h hl] using a
theorem stack_ev (nm : NamesOk fs) (H : ∀ p, Ev (fun n => next n p true) (G p)) : ∀ h p, Deep fs links h p →
    Pops fs links dirOnly ok next pos [p] ((below fs links h p).flatMap (emit dirOnly ok G pos))
  | h, p, D => by
    cases hs : scandir fs p with
    | none =>
      refine ⟨0, 1, fun n _ m st => ?_⟩
      have : below fs links h p = [] := by cases h <;> simp [below, hs]
      rw [this]; simp [stackF, hs]
    | some es =>
      cases h with
      | zero => rw [Deep, hs] at D; cases D
      | succ h =>
        have sub : ∀ e ∈ (es.filter (down links)).reverse, Pops fs links dirOnly ok next pos [pushOf dirOnly e] ((below fs links h (pushOf dirOnly e)).flatMap (emit dirOnly ok G pos)) := fun e he => by
          rw [List.mem_reverse, List.mem_filter] at he
          have q := entry_ok nm hs he.1
          have d := D es hs e he.1 he.2
          refine stack_ev nm H h _ ?_
          unfold pushOf; split
          · exact d
          · exact deep_slash q.1 q.2 _ d
        obtain ⟨M, k, b⟩ := pops_all (out := fun p => (below fs links h p).flatMap (emit dirOnly ok G pos)) ((es.filter (down links)).map (pushOf dirOnly)).reverse (fun p hp => by
          rw [← List.map_reverse, List.mem_map] at hp
          obtain ⟨e, he, rfl⟩ := hp; exact sub e he)
        obtain ⟨N, a⟩ : ∃ N, ∀ n ≥ N, ∀ st, stepF links dirOnly ok (next n) pos es st = some (es.flatMap (fun e => emit dirOnly ok G pos (e.path, down links e)), ((es.filter (down links)).map (pushOf dirOnly)).reverse ++ st) := by
          obtain ⟨N, a⟩ := step_ev (links := links) (dirOnly := dirOnly) (ok := ok) (pos := pos) H es []
          have gen : ∀ (nx : T → Bool → Option (List T)) (es : List Ent) (st : List T) (x : List T) (y : List T), stepF links dirOnly ok nx pos es [] = some (x, y) → stepF links dirOnly ok nx pos es st = some (x, y ++ st) := by
            intro nx es st
            suffices ∀ s0 x y, stepF links dirOnly ok nx pos es s0 = some (x, y) → stepF links dirOnly ok nx pos es (s0 ++ st) = some (x, y ++ st) from fun x y h => this [] x y h
            induction es with
            | nil => intro s0 x y h; simp only [stepF, Option.some.injEq, Prod.mk.injEq] at h ⊢; exact ⟨h.1, by rw [h.2]⟩
            | cons e es ih =>
              intro s0 x y h
              rw [stepF] at h ⊢; dsimp only at h ⊢
              generalize (if links = true then e.dirF else e.dirN) = d at h ⊢
              by_cases hc : (d || !dirOnly) = true
              · rw [if_pos hc] at h
                rw [if_pos hc]
                obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
                obtain ⟨⟨u, v⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
                rw [h1, Option.bind_some]
                have := ih _ _ _ h3
                cases d <;> simp only [if_true, if_false, List.cons_append, Bool.false_eq_true] at this ⊢ <;> rw [this] <;> cases h4 <;> rfl
              · rw [if_neg hc] at h ⊢; exact ih _ _ _ h
          exact ⟨N, fun n hn st => by simpa using gen _ es st _ _ (a n hn)⟩
        refine ⟨max N M, k + 1, fun n hn m st => ?_⟩
        rw [← Nat.add_assoc, List.cons_append, List.nil_append, stackF, hs]; dsimp only
        rw [a n (by omega) st, Option.bind_some]; dsimp only
        rw [b n (by omega) m st, Option.map_map]
        have e : ((es.filter (down links)).map (pushOf dirOnly)).reverse.flatMap (fun p => (below fs links h p).flatMap (emit dirOnly ok G pos)) = ((es.filter (down links)).reverse.flatMap fun e => below fs links h (e.path ++ [47])).flatMap (emit dirOnly ok G pos) := by
          rw [← List.map_reverse, List.flatMap_map, List.flatMap_assoc]
          refine flatMap_congr' fun e he => ?_
          rw [List.mem_reverse, List.mem_filter] at he
          have q := entry_ok nm hs he.1
          unfold pushOf; split
          · rfl
          · rw [below_slash q.1 q.2]
        rw [below, hs]; dsimp only
        rw [List.flatMap_append, List.flatMap_map, ← e]
        congr 1; funext x; simp
end

/-! ### The selectors -/
theorem dropStars_eq : ∀ l, dropStars l = l.dropWhile (· = [42, 42])
  | [] => rfl
  | h :: t => by rw [dropStars, List.dropWhile_cons]; split <;> simp_all [dropStars_eq t]
theorem takeParts_eq : ∀ l, takeParts l = (l.takeWhile (!special ·), l.dropWhile (!special ·))
  | [] => rfl
  | h :: t => by
    rw [takeParts, List.takeWhile_cons, List.dropWhile_cons, takeParts_eq t]
    cases special h <;> simp
section
variable {fs : FS} {o : Opts} {H : Nat}
theorem gives_lit {c : T} {rest : List T} {p : T} {k : Bool} (np : o.pedantic = false) (m : magic c = false) (hk : k = false) : gives fs o H (c :: rest) p k = gives fs o H rest (p ++ c ++ slash rest) false := by
  subst hk
  have : c ≠ [42, 42] := by rintro rfl; revert m; decide
  rw [gives, if_neg this]
  cases special c <;> simp [np, m]
theorem lit_loop (np : o.pedantic = false) : ∀ (rest : List T) (part p : T), gives fs o H rest (p ++ part ++ slash rest) false = gives fs o H (litLoop part rest).2 (p ++ (litLoop part rest).1 ++ slash (litLoop part rest).2) false
  | [], part, p => by rw [litLoop]
  | h :: t, part, p => by
    rw [litLoop]
    cases m : magic h with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [gives_lit np m rfl, ← lit_loop np t]
      simp [slash]
theorem slash_if (rest : List T) (p c : T) : p ++ (if rest ≠ [] then c ++ [47] else c) = p ++ c ++ slash rest := by unfold slash; split <;> simp_all
theorem select_ev (nm : NamesOk fs) (D : ∀ p, Deep fs o.links H p) : ∀ (m : Nat) (parts : List T), parts.length ≤ m → ∀ p k, Ev (fun n => select fs o n parts p k) (gives fs o H parts p k) := by
  intro m
  induction m with
  | zero =>
    intro parts hm p k
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hm)
    refine (Ev.pure _).of_eq (fun n => by rw [select]) ?_
    rw [gives]; cases k <;> simp
  | succ m ih =>
    intro parts hm p k
    cases parts with
    | nil => exact ih [] (Nat.zero_le _) p k
    | cons c rest =>
      have hr : rest.length ≤ m := Nat.le_of_succ_le_succ hm
      by_cases h1 : c = [42, 42]
      · let rest1 := rest.dropWhile (· = [42, 42])
        let x : List T × List T := if o.links then (rest1.takeWhile (!special ·), rest1.dropWhile (!special ·)) else ([], rest1)
        have hx : (if o.links = true then takeParts (dropStars rest) else ([], dropStars rest)) = x := by simp only [x, takeParts_eq, dropStars_eq]; rfl
        have lx : x.2.length ≤ m := by
          have a := dropStars_len rest; have b := takeParts_len (dropStars rest)
          rw [← hx]; split <;> simp <;> omega
        let ok := fun t => decide (x.1 = []) || rmatch o.cs (translate ([42, 42] :: x.1)) t
        have G : ∀ q, Ev (fun n => select fs o n x.2 q true) (gives fs o H x.2 (q) true) := fun q => ih _ lx q true
        obtain ⟨N, j, st⟩ := stack_ev (links := o.links) (dirOnly := decide (x.2 ≠ [])) (ok := ok) (pos := p.length) (next := fun n p k => select fs o n x.2 p k) (G := fun q => gives fs o H x.2 q true) nm G H p (D p)
        have e2 : Ev (fun n => stackF fs o.links (decide (x.2 ≠ [])) ok (fun p k => select fs o n x.2 p k) p.length n [p]) ((below fs o.links H p).flatMap (emit (decide (x.2 ≠ [])) ok (fun q => gives fs o H x.2 q true) p.length)) :=
          ⟨N + j, fun n hn => by
            have := st n (by omega) (n - j) []
            rw [show n - j + j = n by omega, List.append_nil] at this
            show stackF _ _ _ _ _ _ _ _ = _
            rw [this]; cases n - j <;> simp [stackF]⟩
        have e1 : Ev (fun n => if ok [] = true then select fs o n x.2 p k else some []) (if ok [] = true then gives fs o H x.2 p k else []) := by
          by_cases a : ok [] = true
          · simp only [a, if_true]; exact ih _ lx p k
          · simp only [a]; exact Ev.pure _
        refine (e1.bind (G := fun n a => (stackF fs o.links (decide (x.2 ≠ [])) ok (fun p k => select fs o n x.2 p k) p.length n [p]).map (a ++ ·)) (e2.map _)).of_eq (fun n => ?_) ?_
        · rw [select, if_pos h1]
          simp only [hx]; rfl
        · rw [gives, if_pos h1]
          have y1 : (if o.links = true then (rest.dropWhile (· = [42, 42])).takeWhile (!special ·) else []) = x.1 := by simp only [x, rest1]; split <;> rfl
          have y2 : (if o.links = true then (rest.dropWhile (· = [42, 42])).dropWhile (!special ·) else rest.dropWhile (· = [42, 42])) = x.2 := by simp only [x, rest1]; split <;> rfl
          simp only [y1, y2]
          congr 1
          refine flatMap_congr' fun q _ => ?_
          unfold emit
          by_cases z : x.2 = [] <;> simp [z, ok]
      · by_cases h2 : special c = true
        · refine (ih rest hr (p ++ c ++ slash rest) k).of_eq (fun n => ?_) ?_
          · rw [select, if_neg h1, if_pos h2, slash_if]
          · rw [gives, if_neg h1, if_pos h2]
        · by_cases h3 : (!o.pedantic && !magic c) = true
          · have np : o.pedantic = false := by simp at h3; exact h3.1
            refine (ih (litLoop c rest).2 (Nat.le_trans (litLoop_len c rest) hr) (p ++ (litLoop c rest).1 ++ slash (litLoop c rest).2) false).of_eq (fun n => ?_) ?_
            · rw [select, if_neg h1, if_neg h2, if_pos h3]; dsimp only; rw [slash_if]
            · rw [gives, if_neg h1, if_neg h2, if_pos h3]; exact lit_loop np rest c p
          · cases hs : scandir fs p with
            | none =>
              refine (Ev.pure []).of_eq (fun n => ?_) ?_
              · rw [select, if_neg h1, if_neg h2, if_neg h3, hs]
              · rw [gives, if_neg h1, if_neg h2, if_neg h3, hs]; rfl
            | some es =>
              refine (each_ev (F := fun n (e : Ent) => if c = [42] || rmatch o.cs (translate [c]) e.name then (if rest ≠ [] then (if e.dirF then select fs o n rest (e.path ++ [47]) true else some []) else some [e.path]) else some [])
                (g := fun e => if (c = [42] || rmatch o.cs (translate [c]) e.name) && (rest = [] || e.dirF) then (if rest = [] then [e.path] else gives fs o H rest (e.path ++ [47]) true) else []) es fun e _ => ?_).of_eq (fun n => ?_) ?_
              · by_cases a : (decide (c = [42]) || rmatch o.cs (translate [c]) e.name) = true
                · by_cases b : rest = []
                  · simp only [a, b, if_true, ne_eq, not_true, if_false]; exact Ev.pure _
                  · by_cases d : e.dirF = true
                    · simp only [a, b, d, if_true, ne_eq, not_false_eq_true, if_false, Bool.or_true, Bool.and_true]; exact ih rest hr _ true
                    · simp only [a, b, d, if_true, ne_eq, not_false_eq_true, if_false, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true]; exact Ev.pure _
                · simp only [a, Bool.false_and, Bool.false_eq_true, if_false]; exact Ev.pure _
              · rw [select, if_neg h1, if_neg h2, if_neg h3, hs]
              · rw [gives, if_neg h1, if_neg h2, if_neg h3, hs]; rfl
end
theorem globLaw_proven : GlobLaw pathGlob := by
  intro fs root pat case_ links r h nm R
  have D : ∀ p, Deep fs links h p := fun p => deep_of nm R h p fun d _ => R.bound d
  refine ⟨fun a n => ?_, fun a b n => ?_, fun a b => ?_⟩
  · unfold pathGlob parsePattern; rw [if_pos a]
  · unfold pathGlob parsePattern; rw [if_neg a]; dsimp only; rw [if_pos b]
  · let parts := partsOf pat ++ if pat.getLast? = some 47 then [[]] else []
    have hp : parsePattern pat = .ok parts := by
      unfold parsePattern; rw [if_neg a]; dsimp only; rw [if_neg b]; simp only [parts]; split <;> simp
    obtain ⟨N, e⟩ := select_ev (o := optsOf case_ links) nm D parts.length parts (Nat.le_refl _) (joinPF root []) false
    refine ⟨N, fun n hn => ?_⟩
    have e := e n hn
    dsimp only at e
    have key : ∀ (o : Opts), o = optsOf case_ links → pathGlob n fs root pat case_ links = (match parsePattern pat with
      | .error e => .error e
      | .ok parts => .ok ((select fs o n parts (joinPF root []) false).map (List.map (shown root parts.getLast?)))) := by
      rintro o rfl
      have e0 : pathGlob n fs root pat case_ links = (match parsePattern pat with
        | .error e => .error e
        | .ok parts =>
          let paths := select fs (optsOf case_ links) n parts (joinPF root []) false
          let paths := paths.map fun l => if root = [46] then l.map (·.drop 2) else l
          let paths := if parts.getLast? = some [] then paths.map (·.map (·.dropLast)) else if parts.getLast? = some [42, 42] then paths.map (·.map (cutSlash (anchorLen root))) else paths
          .ok (paths.map (·.map fun p => if p = [] then [46] else p))) := by cases case_ <;> rfl
      rw [e0]; cases parsePattern pat with
      | error e => rfl
      | ok parts =>
        dsimp only
        cases select fs (optsOf case_ links) n parts (joinPF root []) false with
        | none => by_cases c2 : parts.getLast? = some [] <;> by_cases c3 : parts.getLast? = some [42, 42] <;> simp [c2, c3]
        | some l =>
          unfold shown
          by_cases c1 : root = [46] <;> by_cases c2 : parts.getLast? = some [] <;> by_cases c3 : parts.getLast? = some [42, 42] <;> simp [c1, c2, c3, List.map_map, Function.comp_def]
    rw [key _ rfl, hp]; dsimp only; rw [e]; rfl
end PyLean.TextLibs.PlGlob
