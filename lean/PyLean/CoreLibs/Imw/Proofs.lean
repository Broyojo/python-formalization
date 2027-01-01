import PyLean.CoreLibs.Imw.Laws

/-! The laws hold for the functions as they are written, and leave one answer for each. -/

namespace PyLean.CoreLibs.Imw
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
theorem then_of {A : Type} {c : Option O × St O S} {r : Option A × St O S} {next : O → St O S → Prop}
    (h1 : ∀ s, c = (none, s) → r = (none, s)) (h2 : ∀ o s, c = (some o, s) → next o s) : Then c r next := by
  rcases c with ⟨_ | o, s⟩
  · exact ⟨fun _ => h1 s rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => (by cases h), fun x h => by cases h; exact h2 o s rfl⟩
/-- Two answers of the same step are one, when the rest leaves one. -/
theorem then_one {A : Type} {c : Option O × St O S} {r q : Option A × St O S} {n m : O → St O S → Prop}
    (h : Then c r n) (k : Then c q m) (e : ∀ o s, c = (some o, s) → n o s → m o s → r = q) : r = q := by
  rcases c with ⟨_ | o, s⟩
  · rw [h.1 rfl, k.1 rfl]
  · exact e o s rfl (h.2 o rfl) (k.2 o rfl)
theorem found_is (s : St O S) : Found W s (found_ W s) := by
  unfold found_
  refine ⟨fun x hx => ?_, fun hg he => ?_, fun hg he => ?_⟩
  · rcases hc : W.call .globals s with ⟨_ | y, t⟩
    · rw [hc] at hx; cases hx
    · rw [hc] at hx; cases hx
      exact then_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
  · rcases hc : W.call .globals s with ⟨_ | y, t⟩
    · rw [hc] at he
      simp only [Option.isSome_iff_ne_none.2 he, if_true]
    · rw [hc] at hg; cases hg
  · rcases hc : W.call .globals s with ⟨_ | y, t⟩
    · rw [hc] at he
      have e : ¬t.exc.isSome = true := by rw [show t.exc = none from he]; exact Bool.false_ne_true
      simp only [if_neg e]
      refine then_of (fun u hu => by simp only [hu]) (fun o u hu => ?_)
      simp only [hu]
      exact then_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
    · rw [hc] at hg; cases hg
theorem found_one {s : St O S} {r q : Option (O × O) × St O S} (h : Found W s r) (k : Found W s q) : r = q := by
  rcases hg : (W.call .globals s).1 with _ | x
  · by_cases he : (W.call .globals s).2.exc = none
    · exact then_one (h.2.2 hg he) (k.2.2 hg he) fun _ _ _ a b => then_one a b fun _ _ _ a b => a.trans b.symm
    · rw [h.2.1 hg he, k.2.1 hg he]
  · exact then_one (h.1 x hg) (k.1 x hg) fun _ _ _ a b => a.trans b.symm
theorem func_is (b : O) (s : St O S) : Func W b s (function_ W b s) := by
  unfold function_
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [if_pos hd]
    rcases hc : W.call (.getItem b (cs "__import__")) s with ⟨_ | y, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => (by cases h), fun _ h => by cases h; rfl⟩
  · rw [if_neg (by rw [hd]; exact Bool.false_ne_true)]
theorem func_one {b : O} {s : St O S} {r q : Option O × St O S} (h : Func W b s r) (k : Func W b s q) : r = q := by
  cases hd : W.isDict b with
  | false => rw [h.2 hd, k.2 hd]
  | true =>
    rcases hi : (W.call (.getItem b (cs "__import__")) s).1 with _ | f
    · rw [(h.1 hd).1 hi, (k.1 hd).1 hi]
    · rw [(h.1 hd).2 f hi, (k.1 hd).2 f hi]
theorem import_is (name : O) (s : St O S) : Imports W name s (import_ W name s) := by
  unfold import_
  refine then_of (fun u hu => by simp only [hu]) (fun fromlist s hs => ?_)
  simp only [hs]
  intro f hf
  cases found_one W hf (found_is W s)
  rcases hc : found_ W s with ⟨_ | ⟨g, b⟩, t⟩
  · exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  · refine ⟨fun h => (by cases h), fun g' b' h i hi => ?_⟩
    cases h
    cases func_one W hi (func_is W b t)
    unfold withBuiltins_
    refine then_of (fun u hu => by simp only [hu, withFunction_]) (fun imp u hu => ?_)
    simp only [hu, withFunction_]
    refine then_of (fun u hu => by simp only [hu, called_]) (fun o v hv => ?_)
    simp only [hv, called_]
    rcases hm : W.call (.lookup name) v with ⟨_ | m, w⟩
    · refine ⟨fun _ h => ?_, fun h => ?_⟩
      · have h : w.exc = none := h
        exact if_neg (by rw [h]; exact Bool.false_ne_true)
      · rcases h with h | h
        · exact absurd rfl h
        · exact if_pos (Option.isSome_iff_ne_none.2 h)
    · exact ⟨fun h => (by cases h), fun _ => rfl⟩
theorem imports_one {name : O} {s : St O S} {r q : Option O × St O S} (h : Imports W name s r) (k : Imports W name s q) : r = q := by
  refine then_one h k fun fromlist t _ h k => ?_
  have h := h _ (found_is W t)
  have k := k _ (found_is W t)
  rcases hc : (found_ W t).1 with _ | ⟨g, b⟩
  · rw [h.1 hc, k.1 hc]
  · refine then_one (h.2 g b hc _ (func_is W b _)) (k.2 g b hc _ (func_is W b _)) fun _ _ _ h k => then_one h k fun _ u _ h k => ?_
    by_cases hm : (W.call (.lookup name) u).1 = none ∧ (W.call (.lookup name) u).2.exc = none
    · rw [h.1 hm.1 hm.2, k.1 hm.1 hm.2]
    · have hm := Decidable.or_iff_not_imp_left.2 fun a b => hm ⟨Classical.not_not.1 a, b⟩
      rw [h.2 hm, k.2 hm]
theorem hooks_is (hooks p : O) (left j : Nat) (s : St O S) : Asks W hooks p j left s (hooks_ W hooks p j left s) := by
  induction left generalizing j s with
  | zero => exact .all j s
  | succ left ih =>
    unfold hooks_
    rcases hc : W.call (.listItem hooks j) s with ⟨_ | hook, t⟩
    · exact .noHook hc
    · rcases hd : W.call (.call hook p) t with ⟨_ | o, u⟩
      · simp only [hd]
        split
        · rename_i h
          refine .raises hc hd fun e he => ?_
          rw [he] at h
          exact Bool.eq_false_iff.2 h
        · rename_i h
          rcases he : u.exc with _ | e
          · rw [he] at h; exact absurd Bool.false_ne_true h
          · rw [he] at h
            exact .next hc hd he (Classical.not_not.1 h) (ih (j + 1) _)
      · simp only [hd]
        exact .gives hc hd
theorem asks_one {hooks p : O} {left j : Nat} {s : St O S} {r q : End O × St O S} (h : Asks W hooks p j left s r) (k : Asks W hooks p j left s q) : r = q := by
  induction h with
  | all => cases k; rfl
  | noHook a => cases k with
    | noHook b => rw [a] at b; cases b; rfl
    | gives b => rw [a] at b; cases b
    | raises b => rw [a] at b; cases b
    | next b => rw [a] at b; cases b
  | gives a a' => cases k with
    | noHook b => rw [a] at b; cases b
    | gives b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'; rfl
    | raises b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'
    | next b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'
  | raises a a' c => cases k with
    | noHook b => rw [a] at b; cases b
    | gives b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'
    | raises b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'; rfl
    | next b b' d d' => rw [a] at b; cases b; rw [a'] at b'; cases b'; rw [c _ d] at d'; cases d'
  | next a a' c c' _ ih => cases k with
    | noHook b => rw [a] at b; cases b
    | gives b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'
    | raises b b' d => rw [a] at b; cases b; rw [a'] at b'; cases b'; rw [d _ c] at c'; cases c'
    | next b b' _ _ d => rw [a] at b; cases b; rw [a'] at b'; cases b'; exact ih d
theorem suffixLoop_is (list : O) (l : List T) (s : St O S) : Adds W list l s (suffixLoop_ W list l s) := by
  induction l generalizing s with
  | nil => exact .all s
  | cons t l ih =>
    unfold suffixLoop_
    rcases hc : W.call (.str t) s with ⟨_ | o, u⟩
    · exact .noStr hc
    · rcases hn : W.num (.append list o) u with ⟨n, v⟩
      show Adds W list (t :: l) s (if (W.num (.append list o) u).1 < 0 then (none, (W.num (.append list o) u).2) else suffixLoop_ W list l (W.num (.append list o) u).2)
      rw [hn]
      dsimp only
      split
      · rename_i h; exact .noAppend hc hn h
      · rename_i h; exact .next hc hn (Int.not_lt.1 h) (ih v)
theorem adds_one {list : O} {l : List T} {s : St O S} {r q : Option O × St O S} (h : Adds W list l s r) (k : Adds W list l s q) : r = q := by
  induction h with
  | all => cases k; rfl
  | noStr a => cases k with
    | noStr b => rw [a] at b; cases b; rfl
    | noAppend b => rw [a] at b; cases b
    | next b => rw [a] at b; cases b
  | noAppend a a' c => cases k with
    | noStr b => rw [a] at b; cases b
    | noAppend b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'; rfl
    | next b b' d => rw [a] at b; cases b; rw [a'] at b'; cases b'; omega
  | next a a' c _ ih => cases k with
    | noStr b => rw [a] at b; cases b
    | noAppend b b' d => rw [a] at b; cases b; rw [a'] at b'; cases b'; omega
    | next b b' _ d => rw [a] at b; cases b; rw [a'] at b'; cases b'; exact ih d
/-- The branches of a Bool and of a sign -/
theorem isFalse {b : Bool} (h : b = false) : ¬b = true := by rw [h]; exact Bool.false_ne_true
theorem cached_is (cache p : O) (e : End O) (u : St O S) : let r := cached_ W cache p (e, u)
    (e = .error → r = (none, u)) ∧ (e = .nobody → r = (some W.nothing, u)) ∧
    ∀ o, e = .importer o → let c := W.num (.setItem cache p o) u; (c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some o, c.2)) := by
  cases e with
  | error => exact ⟨fun _ => rfl, fun h => (by cases h), fun _ h => by cases h⟩
  | nobody => exact ⟨fun h => (by cases h), fun _ => rfl, fun _ h => by cases h⟩
  | importer x => exact ⟨fun h => (by cases h), fun h => (by cases h), fun o h => by cases h; exact ⟨fun h => if_pos h, fun h => if_neg (Int.not_lt.2 h)⟩⟩
theorem low_is (x : Nat) (l : List Nat) (hl : l.length = 8) (h : ∀ i, i < 8 → l[i]? = some (x / 256 ^ i % 256)) : l = low_ x := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 8
  · rw [h i hi, low_, List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [low_]; omega)]
end

theorem law : Law fns where
  import' W name s := import_is W name s
  importModule W name s := then_of (fun u hu => by show importModule_ W name s = _; unfold importModule_; simp only [hu]) (fun o u hu => by show importModule_ W name s = _; unfold importModule_; simp only [hu]; rfl)
  noBlock W name s := ⟨fun h => if_pos h, fun h => if_neg fun k => k h⟩
  importLevel W name a b c n s := then_of (fun u hu => by show importLevel_ W name a b c n s = _; unfold importLevel_; simp only [hu]) (fun o u hu => by show importLevel_ W name a b c n s = _; unfold importLevel_; simp only [hu])
  attr W m a s := then_of (fun u (hu : import_ W m s = _) => by show attr_ W m a s = _; unfold attr_; simp only [hu]) (fun o u (hu : import_ W m s = _) => by show attr_ W m a s = _; unfold attr_; simp only [hu])
  attrString W m a s := then_of (fun u hu => by show attrString_ W m a s = _; unfold attrString_; simp only [hu]) (fun o u hu =>
    then_of (fun v hv => by show attrString_ W m a s = _; unfold attrString_; simp only [hu, hv]) (fun q v hv => by show attrString_ W m a s = attr_ W o q v; unfold attrString_; simp only [hu, hv]))
  reload W m s := by
    have e : fns.reload W m s = reload_ W m s := rfl
    rw [e]; clear e
    unfold reload_
    rcases hc : W.call (.getModule (cs "importlib")) s with ⟨_ | i, t⟩
    · refine ⟨fun _ h => (by cases h), fun _ h => if_pos (Option.isSome_iff_ne_none.2 h), fun _ h => ?_⟩
      have h : t.exc = none := h
      have e : ¬t.exc.isSome = true := by rw [h]; exact Bool.false_ne_true
      dsimp only
      rw [if_neg e]
      exact then_of (fun u (hu : importModule_ W _ t = _) => by rw [hu]; rfl) (fun o u (hu : importModule_ W _ t = _) => by rw [hu]; rfl)
    · exact ⟨fun _ h => (by cases h; rfl), fun h => (by cases h), fun h => by cases h⟩
  pathImporter W cache hooks p s := by
    have e : fns.pathImporter W cache hooks p s = pathImporter_ W cache hooks p s := rfl
    rw [e]; clear e
    unfold pathImporter_
    refine ⟨fun h => if_pos (isFalse h), fun h k => (if_neg (not_not_intro h)).trans (if_pos (isFalse k)), fun h k => ?_⟩
    rw [if_neg (not_not_intro h), if_neg (not_not_intro k)]
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    dsimp only
    rw [if_neg (Int.not_lt.2 h)]
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (not_not_intro h)]
    refine ⟨fun h => if_pos h, fun h e u a => ?_⟩
    rw [if_neg (not_not_intro h), ← asks_one W a (hooks_is W hooks p _ 0 _)]
    exact cached_is W cache p e u
  importer W p s := then_of (fun u hu => by show importer_ W p s = _; unfold importer_; simp only [hu]) (fun o u hu =>
    then_of (fun v hv => by show importer_ W p s = _; unfold importer_; simp only [hu, hv]) (fun q v hv => by show importer_ W p s = pathImporter_ W o q p v; unfold importer_; simp only [hu, hv]))
  setFilter W filter s := by
    have e : fns.setFilter W filter s = setFilter_ W filter s := rfl
    rw [e]; clear e
    unfold setFilter_
    refine ⟨fun h => ?_, fun f h k => ?_⟩
    · have e : (if filter = some W.nothing then none else filter) = none := by
        rcases h with h | h
        · rw [h]; exact ite_self _
        · exact if_pos h
      dsimp only
      rw [e]
      exact if_neg fun h => Bool.false_ne_true h.1
    · have e : (if filter = some W.nothing then none else filter) = some f := by
        rw [h]; exact if_neg fun h => k (Option.some.inj h)
      dsimp only
      rw [e]
      exact ⟨fun c => if_neg fun h => h.2 c, fun c => if_pos ⟨rfl, isFalse c⟩⟩
  getFilter _ _ := rfl
  setMode _ _ _ := rfl
  getMode _ _ := rfl
  getDlopen _ _ := rfl
  setDlopen _ _ _ := rfl
  initDefault W s := by
    have e : fns.initDefault W s = initDefault_ W s := rfl
    rw [e]; clear e
    unfold initDefault_
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    dsimp only
    rw [if_neg (Int.not_le.2 h)]
    exact ⟨fun h => if_pos h, fun h => if_neg (Int.not_le.2 h)⟩
  isDefault _ f s := ⟨fun h => congrArg (·, s) (if_pos h), fun h => congrArg (·, s) (if_neg h)⟩
  isDefaultLazy _ f s := ⟨fun h => congrArg (·, s) (if_pos h), fun h => congrArg (·, s) (if_neg h)⟩
  lockHeld _ s := ⟨fun h => congrArg (some ·, s) (if_pos h), fun h => congrArg (some ·, s) (if_neg (isFalse h))⟩
  acquireLock _ _ := rfl
  releaseLock _ s := ⟨fun h => if_neg (not_not_intro h), fun h => if_pos (isFalse h)⟩
  suffixes W s := then_of (fun u hu => by show suffixes_ W s = _; unfold suffixes_; simp only [hu]) (fun o u hu => by
    have e : fns.suffixes W s = suffixLoop_ W o W.suffixes u := by show suffixes_ W s = _; unfold suffixes_; simp only [hu]
    rw [e]; exact suffixLoop_is W o _ u)
  initFrozen W name s := ⟨fun h => if_pos h, fun h => (if_neg (by rw [h]; decide)).trans (if_pos h), fun h => (if_neg (Int.not_lt.2 (Int.le_of_lt h))).trans (if_neg (Int.ne_of_lt h).symm)⟩
  overrideFrozen _ _ _ := rfl
  overrideMulti W n s := ⟨fun h => if_pos h, fun h k => (if_neg (isFalse h)).trans (if_pos k), fun h k => (if_neg (isFalse h)).trans (if_neg (isFalse k))⟩
  sourceHash W key source s l hl h := by
    show sourceHash_ W key source s = _
    rw [low_is _ l hl h]
    unfold sourceHash_
    cases W.littleEndian
    · exact congrArg (fun x => W.call (.bytes x) s) (List.reverse_reverse _)
    · rfl

/-! ### One answer for each function -/
section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem import_det name s : F.import' W name s = import_ W name s := imports_one W (q.import' W name s) (import_is W name s)
theorem importModule_det name s : F.importModule W name s = importModule_ W name s :=
  then_one (q.importModule W name s) (law.importModule W name s) fun _ _ _ a b => a.trans ((import_det q W _ _).trans b.symm)
theorem noBlock_det name s : F.noBlock W name s = noBlock_ W name s := by
  by_cases h : (W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.") 1) s).1 = 0
  · exact ((q.noBlock W name s).2 h).trans ((importModule_det q W _ _).trans ((law.noBlock W name s).2 h).symm)
  · exact ((q.noBlock W name s).1 h).trans ((law.noBlock W name s).1 h).symm
theorem importLevel_det name a b c n s : F.importLevel W name a b c n s = importLevel_ W name a b c n s :=
  then_one (q.importLevel W name a b c n s) (law.importLevel W name a b c n s) fun _ _ _ a b => a.trans b.symm
theorem attr_det m a s : F.attr W m a s = attr_ W m a s := by
  have h := q.attr W m a s
  rw [import_det q W m s] at h
  exact then_one h (law.attr W m a s) fun _ _ _ a b => a.trans b.symm
theorem attrString_det m a s : F.attrString W m a s = attrString_ W m a s :=
  then_one (q.attrString W m a s) (law.attrString W m a s) fun _ _ _ a b => then_one a b fun _ _ _ a b => a.trans ((attr_det q W _ _ _).trans b.symm)
theorem reload_det m s : F.reload W m s = reload_ W m s := by
  have h := q.reload W m s
  have k := law.reload W m s
  rcases hg : (W.call (.getModule (cs "importlib")) s).1 with _ | i
  · by_cases he : (W.call (.getModule (cs "importlib")) s).2.exc = none
    · have h := h.2.2 hg he
      rw [importModule_det q W] at h
      exact then_one h (k.2.2 hg he) fun _ _ _ a b => a.trans b.symm
    · exact (h.2.1 hg he).trans (k.2.1 hg he).symm
  · exact (h.1 i hg).trans (k.1 i hg).symm
theorem pathImporter_det cache hooks p s : F.pathImporter W cache hooks p s = pathImporter_ W cache hooks p s := by
  have h := q.pathImporter W cache hooks p s
  have k := law.pathImporter W cache hooks p s
  cases h1 : W.isList hooks with
  | false => exact (h.1 h1).trans (k.1 h1).symm
  | true => cases h2 : W.isDict cache with
    | false => exact (h.2.1 h1 h2).trans (k.2.1 h1 h2).symm
    | true =>
      have h := h.2.2 h1 h2
      have k := k.2.2 h1 h2
      by_cases h3 : (W.num (.listSize hooks) s).1 < 0
      · exact (h.1 h3).trans (k.1 h3).symm
      have h := h.2 (Int.not_lt.1 h3)
      have k := k.2 (Int.not_lt.1 h3)
      by_cases h4 : (W.opt (.getRef cache p) (W.num (.listSize hooks) s).2).1 = 0
      · have h := h.2 h4
        have k := k.2 h4
        by_cases h5 : (W.num (.setItem cache p W.nothing) (W.opt (.getRef cache p) (W.num (.listSize hooks) s).2).2.2).1 = 0
        · have a := hooks_is W hooks p (W.num (.listSize hooks) s).1.toNat 0 (W.num (.setItem cache p W.nothing) (W.opt (.getRef cache p) (W.num (.listSize hooks) s).2).2.2).2
          generalize hooks_ W hooks p 0 _ _ = z at a
          obtain ⟨e, u⟩ := z
          have h := h.2 h5 e u a
          have k := k.2 h5 e u a
          cases e with
          | error => exact (h.1 rfl).trans (k.1 rfl).symm
          | nobody => exact (h.2.1 rfl).trans (k.2.1 rfl).symm
          | importer o =>
            have h := h.2.2 o rfl
            have k := k.2.2 o rfl
            by_cases h6 : (W.num (.setItem cache p o) u).1 < 0
            · exact (h.1 h6).trans (k.1 h6).symm
            · exact (h.2 (Int.not_lt.1 h6)).trans (k.2 (Int.not_lt.1 h6)).symm
        · exact (h.1 h5).trans (k.1 h5).symm
      · exact (h.1 h4).trans (k.1 h4).symm
theorem importer_det p s : F.importer W p s = importer_ W p s :=
  then_one (q.importer W p s) (law.importer W p s) fun _ _ _ a b => then_one a b fun _ _ _ a b => a.trans ((pathImporter_det q W _ _ _ _).trans b.symm)
theorem setFilter_det [DecidableEq O] f s : F.setFilter W f s = setFilter_ W f s := by
  have h := q.setFilter W f s
  have k := law.setFilter W f s
  rcases f with _ | f
  · exact (h.1 (.inl rfl)).trans (k.1 (.inl rfl)).symm
  · by_cases e : f = W.nothing
    · subst e; exact (h.1 (.inr rfl)).trans (k.1 (.inr rfl)).symm
    · cases c : W.callable f with
      | true => exact ((h.2 f rfl e).1 c).trans ((k.2 f rfl e).1 c).symm
      | false => exact ((h.2 f rfl e).2 c).trans ((k.2 f rfl e).2 c).symm
theorem getFilter_det s : F.getFilter W s = getFilter_ s := q.getFilter W s
theorem setMode_det n s : F.setMode W n s = setMode_ n s := q.setMode W n s
theorem getMode_det s : F.getMode W s = getMode_ s := q.getMode W s
theorem getDlopen_det s : F.getDlopen W s = getDlopen_ s := q.getDlopen W s
theorem setDlopen_det n s : F.setDlopen W n s = setDlopen_ n s := q.setDlopen W n s
theorem initDefault_det s : F.initDefault W s = initDefault_ W s := by
  have h := q.initDefault W s
  have k := law.initDefault W s
  by_cases h1 : (W.opt (.getRefString W.builtins (cs "__import__")) s).1 ≤ 0
  · exact (h.1 h1).trans (k.1 h1).symm
  · have h := h.2 (Int.not_le.1 h1)
    have k := k.2 (Int.not_le.1 h1)
    dsimp only at h k
    rcases Int.lt_or_le 0 (W.opt (.getRefString W.builtins (cs "__lazy_import__")) { (W.opt (.getRefString W.builtins (cs "__import__")) s).2.2 with importFunc := (W.opt (.getRefString W.builtins (cs "__import__")) s).2.1 }).1 with h2 | h2
    · exact (h.2 h2).trans (k.2 h2).symm
    · exact (h.1 h2).trans (k.1 h2).symm
theorem isDefault_det [DecidableEq O] f s : F.isDefault W f s = isDefault_ f s := by
  by_cases h : f = s.importFunc
  · exact ((q.isDefault W f s).1 h).trans ((law.isDefault W f s).1 h).symm
  · exact ((q.isDefault W f s).2 h).trans ((law.isDefault W f s).2 h).symm
theorem isDefaultLazy_det [DecidableEq O] f s : F.isDefaultLazy W f s = isDefaultLazy_ f s := by
  by_cases h : f = s.lazyImportFunc
  · exact ((q.isDefaultLazy W f s).1 h).trans ((law.isDefaultLazy W f s).1 h).symm
  · exact ((q.isDefaultLazy W f s).2 h).trans ((law.isDefaultLazy W f s).2 h).symm
theorem lockHeld_det s : F.lockHeld W s = lockHeld_ W s := by
  cases h : s.locked with
  | true => exact ((q.lockHeld W s).1 h).trans ((law.lockHeld W s).1 h).symm
  | false => exact ((q.lockHeld W s).2 h).trans ((law.lockHeld W s).2 h).symm
theorem acquireLock_det s : F.acquireLock W s = acquireLock_ W s := q.acquireLock W s
theorem releaseLock_det s : F.releaseLock W s = releaseLock_ W s := by
  cases h : s.mine with
  | true => exact ((q.releaseLock W s).1 h).trans ((law.releaseLock W s).1 h).symm
  | false => exact ((q.releaseLock W s).2 h).trans ((law.releaseLock W s).2 h).symm
theorem suffixes_det s : F.suffixes W s = suffixes_ W s :=
  then_one (q.suffixes W s) (law.suffixes W s) fun _ _ _ a b => adds_one W a b
theorem initFrozen_det name s : F.initFrozen W name s = initFrozen_ W name s := by
  have h := q.initFrozen W name s
  have k := law.initFrozen W name s
  rcases Int.lt_trichotomy (W.num (.importFrozen name) s).1 0 with h1 | h1 | h1
  · exact (h.1 h1).trans (k.1 h1).symm
  · exact (h.2.1 h1).trans (k.2.1 h1).symm
  · exact (h.2.2 h1).trans (k.2.2 h1).symm
theorem overrideFrozen_det n s : F.overrideFrozen W n s = overrideFrozen_ W n s := q.overrideFrozen W n s
theorem overrideMulti_det n s : F.overrideMulti W n s = overrideMulti_ W n s := by
  have h := q.overrideMulti W n s
  have k := law.overrideMulti W n s
  cases h1 : W.main with
  | true => exact (h.1 h1).trans (k.1 h1).symm
  | false => cases h2 : W.gilDisabled with
    | true => exact (h.2.1 h1 h2).trans (k.2.1 h1 h2).symm
    | false => exact (h.2.2 h1 h2).trans (k.2.2 h1 h2).symm
theorem sourceHash_det key source s : F.sourceHash W key source s = sourceHash_ W key source s := by
  have a : (low_ (W.keyedHash (key % 2 ^ 64).toNat source)).length = 8 := by simp [low_]
  have b : ∀ i, i < 8 → (low_ (W.keyedHash (key % 2 ^ 64).toNat source))[i]? = some (W.keyedHash (key % 2 ^ 64).toNat source / 256 ^ i % 256) := fun i hi => by
    rw [low_, List.getElem?_map, List.getElem?_range hi]; rfl
  exact (q.sourceHash W key source s _ a b).trans (law.sourceHash W key source s _ a b).symm
end
end PyLean.CoreLibs.Imw
