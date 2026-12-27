import PyLean.TextLibs.Gp.Tape
import PyLean.TextLibs.PathPxExt

/-!
Laws of Lib/genericpath.py that do not follow its text: the tests of a path fit together when `os.stat` and `os.lstat` are functions of
the path; `_commonprefix` gives the longest common prefix; `_splitext` splits at the last dot of the last component; `_check_arg_types`
raises exactly for a wrong or a second kind.
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### The tests of a path -/

section
variable {σ O : Type}

/-- `os.stat` and `os.lstat` are functions of the path that change nothing, with a mode, an inode and a device; the tests of `stat`
look at the type bits of the mode (Lib/stat.py:50-72); numbers and booleans are those of Python. -/
structure Files (W : XWorld σ O) (st lst : O → Except (Exn O) O) (mode : O → Nat) (ino dev : O → Int) : Prop where
  stat : ∀ p s, W.call (W.glob "os.stat") [p] s = (st p, s)
  lstat : ∀ p s, W.call (W.glob "os.lstat") [p] s = (lst p, s)
  mode : ∀ o s, W.getattr o "st_mode" s = (.ok (W.int (mode o)), s)
  ino : ∀ o s, W.getattr o "st_ino" s = (.ok (W.int (ino o)), s)
  dev : ∀ o s, W.getattr o "st_dev" s = (.ok (W.int (dev o)), s)
  reg : ∀ (m : Nat) s, W.call (W.glob "stat.S_ISREG") [W.int m] s = (.ok (W.bool (decide (m &&& 0o170000 = 0o100000))), s)
  dir : ∀ (m : Nat) s, W.call (W.glob "stat.S_ISDIR") [W.int m] s = (.ok (W.bool (decide (m &&& 0o170000 = 0o040000))), s)
  lnk : ∀ (m : Nat) s, W.call (W.glob "stat.S_ISLNK") [W.int m] s = (.ok (W.bool (decide (m &&& 0o170000 = 0o120000))), s)
  eq : ∀ (i j : Int) s, W.op .eq [W.int i, W.int j] s = (.ok (W.bool (decide (i = j))), s)
  truth : ∀ b s, W.truth (W.bool b) s = (.ok b, s)

/-- The result of a call is there, and `test` holds of it. -/
def there (r : Except (Exn O) O) (test : O → Bool) : Bool := match r with | .ok o => test o | .error _ => false
end

/-- When `os.stat` and `os.lstat` are functions of the path, and each error of them is an `OSError` or a `ValueError`: `exists(p)` is
true exactly if `os.stat(p)` gives something, `lexists(p)` if `os.lstat(p)` does; `isfile(p)` and `isdir(p)` are never both true, and
either is true only if `exists(p)` is; `islink(p)` only if `lexists(p)` is; `samefile(p, q)` is true for existing `p` and `q` exactly if
inode and device are equal, so `samefile(p, p)` is true for a `p` that exists, and `samefile(q, p)` is `samefile(p, q)`. -/
def TestsFit : Prop :=
  ∀ (σ O : Type) (W : XWorld σ O) (st lst : O → Except (Exn O) O) (mode : O → Nat) (ino dev : O → Int), Files W st lst mode ino dev →
    (∀ p e, st p = .error e ∨ lst p = .error e → osOrValue W e = true) →
    ∃ ex lex file dir link : O → Bool, ∀ p s,
      existsP "os.stat" W p s = (.ok (W.bool (ex p)), s) ∧ existsP "os.lstat" W p s = (.ok (W.bool (lex p)), s) ∧
      modeP "os.stat" "stat.S_ISREG" osOrValue W p s = (.ok (W.bool (file p)), s) ∧
      modeP "os.stat" "stat.S_ISDIR" osOrValue W p s = (.ok (W.bool (dir p)), s) ∧
      modeP "os.lstat" "stat.S_ISLNK" osValueAttr W p s = (.ok (W.bool (link p)), s) ∧
      (ex p = true ↔ ∃ o, st p = .ok o) ∧ (lex p = true ↔ ∃ o, lst p = .ok o) ∧
      ¬(file p = true ∧ dir p = true) ∧ (file p = true ∨ dir p = true → ex p = true) ∧ (link p = true → lex p = true) ∧
      ∀ q, ex p = true → ex q = true → ∃ same : Bool, samefileP "os.stat" W (p, q) s = (.ok (W.bool same), s) ∧
        samefileP "os.stat" W (q, p) s = (.ok (W.bool same), s) ∧ (p = q → same = true) ∧
        ∀ o o', st p = .ok o → st q = .ok o' → (same = true ↔ ino o = ino o' ∧ dev o = dev o')

theorem testsFit_proven : TestsFit := by
  intro σ O W st lst mode ino dev F E
  have ex (fn : String) (f : O → Except (Exn O) O) (h : ∀ p s, W.call (W.glob fn) [p] s = (f p, s)) (hE : ∀ p e, f p = .error e → osOrValue W e = true) (p s) :
      existsP fn W p s = (.ok (W.bool (there (f p) fun _ => true)), s) := by
    simp only [existsP, tryX, bind_run, g, h]
    cases hf : f p with
    | ok o => simp [there, pure_run]
    | error e => simp [there, hE p e hf, pure_run]
  have mo (fn test : String) (f : O → Except (Exn O) O) (T : O → Bool) (c : {σ O : Type} → XWorld σ O → Exn O → Bool)
      (h : ∀ p s, W.call (W.glob fn) [p] s = (f p, s)) (ht : ∀ o s, W.call (W.glob test) [W.int (mode o)] s = (.ok (W.bool (T o)), s))
      (hE : ∀ p e, f p = .error e → c W e = true) (p s) : modeP fn test c W p s = (.ok (W.bool (there (f p) T)), s) := by
    have e : (some <$> W.call (W.glob fn) [p] : JM σ O (Option O)) = (W.call (W.glob fn) [p] >>= fun a => pure (some a)) := rfl
    simp only [modeP, g, bind_run, tryX, e, h]
    cases hf : f p with
    | ok o => simp [there, pure_run, bind_run, F.mode, ht]
    | error e => simp [there, hE p e hf, pure_run]
  have E1 := fun p e h => E p e (.inl h)
  have E2 := fun p e h => E p e (.inr h)
  refine ⟨fun p => there (st p) fun _ => true, fun p => there (lst p) fun _ => true, fun p => there (st p) fun o => decide (mode o &&& 0o170000 = 0o100000),
    fun p => there (st p) fun o => decide (mode o &&& 0o170000 = 0o040000), fun p => there (lst p) fun o => decide (mode o &&& 0o170000 = 0o120000),
    fun p s => ⟨ex _ st F.stat E1 p s, ex _ lst F.lstat E2 p s, mo _ _ st _ osOrValue F.stat (fun o s => F.reg _ s) E1 p s,
      mo _ _ st _ osOrValue F.stat (fun o s => F.dir _ s) E1 p s, mo _ _ lst _ osValueAttr F.lstat (fun o s => F.lnk _ s) (fun p e h => by simp [osValueAttr, E2 p e h]) p s,
      ?_, ?_, ?_, ?_, ?_, fun q hp hq => ?_⟩⟩
  · dsimp only; cases st p <;> simp [there]
  · dsimp only; cases lst p <;> simp [there]
  · dsimp only; cases st p <;> simp only [there, decide_eq_true_eq, Bool.false_eq_true, false_and, not_false_eq_true]; omega
  · dsimp only; cases st p <;> simp [there]
  · dsimp only; cases lst p <;> simp [there]
  · cases h1 : st p with
    | error e => simp [there, h1] at hp
    | ok o =>
      cases h2 : st q with
      | error e => simp [there, h2] at hq
      | ok o' =>
        have go (a b o o') (h1 : st a = .ok o) (h2 : st b = .ok o') : samefileP "os.stat" W (a, b) s = (.ok (W.bool (decide (ino o = ino o' ∧ dev o = dev o'))), s) := by
          simp only [samefileP, samestatP, bind_run, g, F.stat, h1, h2, F.ino, F.eq, F.truth]
          by_cases h : ino o = ino o' <;> simp [h, bind_run, F.dev, F.eq, pure_run]
        refine ⟨_, go p q o o' h1 h2, ?_, ?_, ?_⟩
        · rw [go q p o' o h2 h1]
          have : (ino o' = ino o ∧ dev o' = dev o) ↔ (ino o = ino o' ∧ dev o = dev o') := by constructor <;> (rintro ⟨a, b⟩; exact ⟨a.symm, b.symm⟩)
          simp only [this]
        · rintro rfl; rw [h1] at h2; cases h2; simp
        · rintro _ _ h h'; cases h; cases h'; simp

/-! ### `_check_arg_types` -/

/-- When `isinstance` is a function of the object, `kind x` being `some false` for a `str`, `some true` for `bytes` and `none` for anything else:
`_check_arg_types(f, *args)` gives `None` if all arguments are `str` or all are `bytes` (also without any), and changes nothing. If one is neither,
the first such argument is named in the `TypeError`, whatever the others are; else both kinds are there, and it is the other `TypeError`. -/
def CheckLaw : Prop :=
  ∀ (σ O : Type) (W : XWorld σ O) (kind : O → Option Bool) (funcname : O) (args : List O) (s : σ),
    (∀ x s, W.isinst x "str" s = (.ok (decide (kind x = some false)), s)) → (∀ x s, W.isinst x "bytes" s = (.ok (decide (kind x = some true)), s)) →
    (∀ b, (∀ x ∈ args, kind x = some b) → checkP W (funcname, args) s = (.ok W.none, s)) ∧
    ((∀ x ∈ args, kind x ≠ none) → some false ∈ args.map kind → some true ∈ args.map kind →
      checkP W (funcname, args) s = (.error (W.exc "TypeError" (cs "Can't mix strings and bytes in path components")), s)) ∧
    (∀ (l : List O) (x : O) (r : List O), args = l ++ x :: r → (∀ y ∈ l, kind y ≠ none) → kind x = none → checkP W (funcname, args) s = notPathP W funcname x s)

theorem checkLaw_proven : CheckLaw := by
  intro σ O W kind funcname args s h1 h2
  have go : ∀ (l r : List O) (a b : Bool), (∀ y ∈ l, kind y ≠ none) →
      checkGo W funcname (l ++ r) a b s = checkGo W funcname r (a || decide (some false ∈ l.map kind)) (b || decide (some true ∈ l.map kind)) s := by
    intro l; induction l with
    | nil => intro r a b _; simp
    | cons x l ih =>
      intro r a b h
      have hl := fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.cons_append, checkGo, bind_run, h1, h2]
      cases hk : kind x with
      | none => exact absurd hk (h x List.mem_cons_self)
      | some c => cases c <;> simp [ih _ _ _ hl, bind_run, h2, hk]
  refine ⟨fun b hb => ?_, fun hk ha hb => ?_, fun l x r hl hk hx => ?_⟩
  · have := go args [] false false (fun y hy => by rw [hb y hy]; simp)
    rw [List.append_nil] at this
    have no : ∀ c, some c ∈ args.map kind → c = b := by
      intro c hc; obtain ⟨y, hy, e⟩ := List.mem_map.1 hc; rw [hb y hy] at e; exact (Option.some.inj e).symm
    simp only [checkP, this, checkGo]
    have : ¬(some false ∈ args.map kind ∧ some true ∈ args.map kind) := fun h => by have := (no _ h.1).trans (no _ h.2).symm; cases this
    by_cases h : some false ∈ args.map kind
    · have h' : some true ∉ args.map kind := fun h' => this ⟨h, h'⟩
      simp only [h, h', decide_true, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, ite_false, pure_run]
    · simp only [h, decide_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false, pure_run]
  · have := go args [] false false hk
    rw [List.append_nil] at this
    simp only [checkP, this, checkGo, ha, hb]; simp [raise_run]
  · subst hl
    simp only [checkP, go l (x :: r) false false hk, checkGo, bind_run, h1, h2, hx]
    simp [bind_run, h2, hx]

/-! ### `_splitext` -/

/-- A `str` or `bytes`. -/
def txt (b : Bool) (t : PStr) : V := if b then .bytes t else .str t

theorem bound0 (n : Nat) : sliceBound n 0 = 0 := by simp [sliceBound]
theorem boundN (n i : Nat) (h : i ≤ n) : sliceBound n (i : Int) = i := by
  unfold sliceBound; rw [if_neg (by omega)]; simp; omega

theorem slice_txt (b : Bool) (p : List Nat) (i j : Nat) (hi : i ≤ p.length) (hj : j ≤ p.length) (s : St) :
    real.op .slice [txt b p, .int i, .int j] s = (.ok (txt b ((p.drop i).take (j - i))), s) := by
  have : pySlice p i j = (p.drop i).take (j - i) := by simp only [pySlice, boundN _ _ hi, boundN _ _ hj]
  rw [← this]
  cases b <;> rfl
theorem slice_to (b : Bool) (p : List Nat) (j : Nat) (hj : j ≤ p.length) (s : St) :
    real.op .slice [txt b p, .none, .int j] s = (.ok (txt b (p.take j)), s) := by
  have : pySlice p 0 j = p.take j := by simp only [pySlice, bound0, boundN _ _ hj, List.drop_zero, Nat.sub_zero]
  rw [← this]
  cases b <;> rfl
theorem slice_from (b : Bool) (p : List Nat) (i : Nat) (hi : i ≤ p.length) (s : St) :
    real.op .slice [txt b p, .int i, .none] s = (.ok (txt b (p.drop i)), s) := by
  have : pySlice p i (p.length : Nat) = p.drop i := by
    simp only [pySlice, boundN _ _ hi, boundN _ _ (Nat.le_refl _)]
    exact List.take_of_length_le (by simp)
  rw [← this]
  cases b <;> rfl

theorem dots_run (b : Bool) (p : List Nat) (d : Nat) (hd : d < p.length) : ∀ (k n i : Nat) (s : St), d ≤ k + i → k < n →
    whileX (dotsPass real (txt b p) (txt b [46]) (.int d)) n (.int i) s =
      (.ok (if Path.splitextL.go p d k i then some (.tup (.chain [txt b (p.take d), txt b (p.drop d)])) else none), s)
  | k, 0, i, s, _, h => absurd h (Nat.not_lt_zero _)
  | k, n + 1, i, s, h1, h2 => by
    have q1 : real.prim "<" [.int i, .int d] s = (.ok (.bool (decide ((i : Int) < d))), s) := rfl
    have q2 (c : Bool) (s : St) : real.truth (.bool c) s = (.ok c, s) := rfl
    have q3 (s : St) : real.op .add [.int i, real.int 1] s = (.ok (.int ((i + 1 : Nat) : Int)), s) := rfl
    have q4 (s : St) : real.prim "+=" [.int i, real.int 1] s = (.ok (.int ((i + 1 : Nat) : Int)), s) := rfl
    have q5 (a c : PStr) (s : St) : real.prim "!=" [txt b a, txt b c] s = (.ok (.bool (decide (a ≠ c))), s) := by
      have e (x y : V) (h : tpCmp "ne" "ne" "!=" x y (fun i j => i ≠ j) = pure (.bool (decide (x ≠ y)))) : real.prim "!=" [x, y] s = (.ok (.bool (decide (x ≠ y))), s) := by
        show tpCmp "ne" "ne" "!=" x y (fun i j => i ≠ j) s = _
        rw [h]; rfl
      cases b
      · exact (e (.str a) (.str c) rfl).trans (by simp [V.str.injEq])
      · exact (e (.bytes a) (.bytes c) rfl).trans (by simp [V.bytes.injEq])
    simp only [whileX, dotsPass, bind_run, q1, q2]
    by_cases hlt : (i : Int) < d
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hc : (p.drop i).take (i + 1 - i) = [p.getD i 0] := by
        have hi : i < p.length := by omega
        rw [List.drop_eq_getElem_cons hi, show i + 1 - i = 1 by omega]
        simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have cond : decide ([p.getD i 0] ≠ [46]) = (p.getD i 0 != 46) := by simp [bne, BEq.beq]
      simp only [hlt, decide_true, ite_true, bind_run, q3, slice_txt b p i (i + 1) (by omega) (by omega), q5, q2, hc, cond, Path.splitextL.go]
      cases hx : p.getD i 0 != 46 with
      | true =>
        have e1 : real.none = V.none := rfl
        simp only [ite_true, bind_run, e1, slice_to b p d (by omega), slice_from b p d (by omega), pure_run]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_run, q4, pure_run]
        exact dots_run b p d hd k n (i + 1) s (by omega) (by omega)
    · have : Path.splitextL.go p d k i = false := by cases k <;> simp [Path.splitextL.go, hlt]
      simp [hlt, pure_run, this]

/-- For every `str` or `bytes` `p`, a separator of one character, perhaps another one, and the dot, all of the kind of `p`:
`_splitext(p, sep, altsep, '.')` is a pair `(root, ext)` of that kind with `root + ext == p`; with `T` the part of `p` after the last
separator, `ext` is the part of `T` from its last dot on if something other than a dot is before that in `T`, and empty if there is no such dot:
so it has no other dot and no separator, and leading dots of `T` never start it. -/
def SplitextLaw : Prop :=
  ∀ (b : Bool) (p : PStr) (sep : Nat) (alt : Option Nat) (s : St) (n : Nat), p.length < n →
    ∃ root ext T pre, splitextP n real (txt b p, txt b [sep], (match alt with | some a => txt b [a] | none => .none), txt b [46]) s =
        (.ok (.tup (.chain [txt b root, txt b ext])), s) ∧
      root ++ ext = p ∧ p = pre ++ T ∧ sep ∉ T ∧ (∀ a, alt = some a → a ∉ T) ∧ (pre = [] ∨ pre.getLast? = some sep ∨ ∃ a, alt = some a ∧ pre.getLast? = some a) ∧
      Path.ExtOf T ext

theorem rfind_cut (c : Nat) (p : List Nat) : -1 ≤ Path.rfind c p ∧ Path.rfind c p < p.length := by
  have h1 := Path.rfind_lt c p
  refine ⟨?_, h1⟩
  unfold Path.rfind
  split
  · rename_i i hi
    have := (List.findIdx?_eq_some_iff_findIdx_eq.1 hi).1
    simp at this; omega
  · omega

theorem splitext_run (b : Bool) (p : PStr) (sep : Nat) (alt : Option Nat) (s : St) (n : Nat) (h : p.length < n) :
    splitextP n real (txt b p, txt b [sep], (match alt with | some a => txt b [a] | none => .none), txt b [46]) s =
      (.ok (.tup (.chain [txt b (Path.splitextL p sep alt).1, txt b (Path.splitextL p sep alt).2])), s) := by
  have r (c : Nat) (s : St) : real.op (.meth "rfind") [txt b p, txt b [c]] s = (.ok (.int (Path.rfind c p)), s) := by cases b <;> rfl
  have q2 (c : Bool) (s : St) : real.truth (.bool c) s = (.ok c, s) := rfl
  have q6 (i j : Int) (s : St) : real.prim ">" [.int i, .int j] s = (.ok (.bool (decide (i > j))), s) := rfl
  have whole (s : St) : wholeP real (txt b p) s = (.ok (.tup (.chain [txt b p, txt b []])), s) := by
    simp only [wholeP, bind_run]
    have := slice_to b p 0 (Nat.zero_le _) s
    rw [show real.op .slice [txt b p, real.none, real.int 0] s = _ from this]; rfl
  have main (i : Int) (hi : -1 ≤ i) (hi' : i < p.length) (hs : i = Path.sepIdx p sep alt) (s : St) : (do
      let dot ← real.op (.meth "rfind") [txt b p, txt b [46]]
      let r ← real.prim ">" [dot, .int i]
      if ← real.truth r then
        let k ← real.op .add [.int i, real.int 1]
        let r ← whileX (dotsPass real (txt b p) (txt b [46]) dot) n k
        orWhole real (txt b p) r
      else wholeP real (txt b p) : JM St V V) s = (.ok (.tup (.chain [txt b (Path.splitextL p sep alt).1, txt b (Path.splitextL p sep alt).2])), s) := by
    simp only [bind_run, r, q6, q2, Path.splitextL, ← hs]
    by_cases hd : Path.rfind 46 p > i
    · have q3 (s : St) : real.op .add [.int i, real.int 1] s = (.ok (.int (((i + 1).toNat : Nat) : Int)), s) := by
        have : (((i + 1).toNat : Nat) : Int) = i + 1 := by omega
        rw [this]; rfl
      obtain ⟨d, hd'⟩ : ∃ d : Nat, Path.rfind 46 p = d := ⟨(Path.rfind 46 p).toNat, by omega⟩
      have hb := (rfind_cut 46 p).2
      simp only [hd, decide_true, ite_true, bind_run, q3]
      rw [hd'] at hb ⊢
      simp only [dots_run b p d (by omega) p.length n (i + 1).toNat s (by omega) h, Int.toNat_natCast]
      cases Path.splitextL.go p d p.length (i + 1).toNat <;> simp [orWhole, pure_run, whole]
    · simp [hd, whole]
  unfold splitextP
  cases alt with
  | none =>
    have q1 (s : St) : real.truth V.none s = (.ok false, s) := rfl
    simp only [bind_run, r, q1, Bool.false_eq_true, ite_false, pure_run]
    have := main _ (rfind_cut sep p).1 (rfind_cut sep p).2 rfl s
    simp only [bind_run, r] at this
    exact this
  | some a =>
    have q1 (s : St) : real.truth (txt b [a]) s = (.ok true, s) := by cases b <;> rfl
    have q7 (i j : Int) (s : St) : g real "max" [.int i, .int j] s = (.ok (.int (max i j)), s) := rfl
    simp only [bind_run, r, q1, ite_true, q7]
    have h1 := rfind_cut sep p; have h2 := rfind_cut a p
    have := main (max (Path.rfind sep p) (Path.rfind a p)) (by omega) (by omega) rfl s
    simp only [bind_run, r] at this
    exact this

theorem splitextLaw_proven : SplitextLaw := by
  intro b p sep alt s n h
  have hidx : -1 ≤ Path.sepIdx p sep alt ∧ Path.sepIdx p sep alt < p.length := by
    have h1 := rfind_cut sep p
    cases alt with
    | none => exact h1
    | some a => have h2 := rfind_cut a p; simp only [Path.sepIdx]; omega
  obtain ⟨h1, h2⟩ := Path.ext_cases p sep alt hidx.1
  refine ⟨_, _, _, _, splitext_run b p sep alt s n h, h1, (List.take_append_drop _ p).symm, ?_, ?_, ?_, h2⟩
  · refine Path.not_mem_drop sep p _ ?_
    cases alt <;> simp only [Path.sepIdx] <;> omega
  · rintro a rfl
    refine Path.not_mem_drop a p _ ?_
    simp only [Path.sepIdx]; omega
  · have key (c : Nat) (hc : Path.sepIdx p sep alt = Path.rfind c p) (h0 : 0 ≤ Path.rfind c p) : (p.take (Path.sepIdx p sep alt + 1).toNat).getLast? = some c := by
      have hg := Path.rfind_get c p h0
      have hlt := (rfind_cut c p).2
      rw [hc]
      obtain ⟨d, hd⟩ : ∃ d : Nat, Path.rfind c p = d := ⟨(Path.rfind c p).toNat, by omega⟩
      rw [hd] at hg ⊢
      have hdl : d < p.length := by omega
      have : ((d : Int) + 1).toNat = d + 1 := by omega
      rw [this, List.take_add_one, List.getElem?_eq_getElem hdl]
      simp [List.getD_eq_getElem?_getD, hdl] at hg
      simp [hg]
    by_cases h0 : Path.sepIdx p sep alt = -1
    · exact .inl (by rw [h0]; rfl)
    · cases alt with
      | none => exact .inr (.inl (key sep rfl (by have : Path.sepIdx p sep none = Path.rfind sep p := rfl; omega)))
      | some a =>
        have e : Path.sepIdx p sep (some a) = max (Path.rfind sep p) (Path.rfind a p) := rfl
        by_cases hle : Path.rfind a p ≤ Path.rfind sep p
        · exact .inr (.inl (key sep (by omega) (by omega)))
        · exact .inr (.inr ⟨a, rfl, key a (by omega) (by omega)⟩)

end PyLean.TextLibs.Gp
