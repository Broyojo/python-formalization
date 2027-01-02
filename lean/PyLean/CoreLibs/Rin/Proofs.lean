import PyLean.CoreLibs.Rsc.Proofs
import PyLean.CoreLibs.Rin.Laws

/-! The functions of Rin do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Rin
open Rsc
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section
variable {O S : Type}
/-- The same as then_eq and the others, for any statement -/
theorem then_iff {A : Type} {c : Option A × St O S} {f : St O S → Prop} {g : A → St O S → Prop} : Then c f g ↔ ask c f g := by rcases c with ⟨_ | a, s⟩ <;> simp [Then, ask]
theorem look_iff {c : Got O × St O S} {f m : St O S → Prop} {g : O → St O S → Prop} : Look c f m g ↔ found c f m g := by rcases c with ⟨_ | _ | a, s⟩ <;> simp [Look, found]
theorem after_iff {c : Int × St O S} {f : St O S → Prop} {g : Int → St O S → Prop} : After c f g ↔ below c f g := by
  unfold After below; by_cases h : c.1 < 0
  · simp [h, show ¬0 ≤ c.1 by omega]
  · simp [h, show 0 ≤ c.1 by omega]
theorem pair_s {A B : Type} {m : A} {x : B} {P : Prop} {Q : A → B → Prop} : ((some (m, x) = none → P) ∧ ∀ a b, some (m, x) = some (a, b) → Q a b) ↔ Q m x := by simp
variable {W : World O S}
theorem encoding_iff {fp : O} {s : St O S} {next : Option (List Nat) → St O S → Prop} : Encoding W fp s next ↔ next (encoding_ W fp s).1 (encoding_ W fp s).2 := by
  unfold Encoding encoding_; by_cases h : W.isStdin fp = true
  · rw [way_t h, ite_eq_left h, look_iff]; rcases W.look (.sys (u "stdin")) s with ⟨_ | _ | a, s⟩ <;> simp only [found]
    by_cases h1 : W.isNone a = true
    · rw [way_t h1, ite_eq_left h1]
    · rw [way_f h1, ite_eq_right h1, look_iff]; rcases W.encodingOf a s with ⟨_ | _ | e, s⟩ <;> simp only [found]
      by_cases h2 : W.kind e = .str
      · rw [way_t h2, ite_eq_left h2, then_iff]; rcases W.utf8 e s with ⟨_ | t, s⟩ <;> simp only [ask]
      · rw [way_f h2, ite_eq_right h2]
  · rw [way_f h, ite_eq_right h]
theorem prompt_iff {n : Str} {s : St O S} {next : List Nat → St O S → Prop} : Prompt W n s next ↔ next (prompt_ W n s).1 (prompt_ W n s).2 := by
  unfold Prompt prompt_; rw [look_iff]; rcases W.look (.sys n) s with ⟨_ | _ | a, s⟩ <;> simp only [found]
  rw [then_iff]; rcases W.strOf a s with ⟨_ | p, s⟩ <;> simp only [ask]
  by_cases h2 : W.kind p = .str
  · rw [way_t h2, ite_eq_left h2, then_iff]; rcases W.utf8 p s with ⟨_ | t, s⟩ <;> simp only [ask]
  · rw [way_f h2, ite_eq_right h2]
theorem parse_iff {p n : O} {fl a} {s : St O S} {r} : ParseSays W p n fl a s r ↔ r = parseOne_ W p n fl a s := by
  unfold ParseSays parseOne_; rw [encoding_iff, prompt_iff, prompt_iff]; dsimp only
  generalize W.parse p n _ _ _ fl a _ = c; rcases c with ⟨⟨m, x⟩ | k, s⟩
  · simp
  · by_cases h : k = 11 <;> simp [h, eof, Way]
theorem text_iff {e : Exc O} {x : O} {s r : St O S} : TextSays W e x s r ↔ r = fixText_ W e x s := by
  unfold TextSays fixText_; rw [then_iff]; rcases W.splitlines x s with ⟨_ | xs, s⟩ <;> simp only [ask]
  rw [then_iff]; rcases W.linenoOf e s with ⟨_ | l, s⟩ <;> simp only [ask]
  generalize W.asInt l s = c; rcases c with ⟨n, s⟩
  by_cases h : n ≤ 0 ∨ n > xs.length
  · simp only [ite_eq_left h, h, true_imp_iff]; refine ⟨fun q => q.2, fun q => ⟨fun i y h1 h2 => ?_, q⟩⟩
    have := (List.getElem?_eq_some_iff.1 h2).1; omega
  · simp only [ite_eq_right h, h, false_imp_iff, and_true]
    obtain ⟨i, rfl⟩ : ∃ i : Nat, n = (i : Int) + 1 := ⟨(n - 1).toNat, by omega⟩
    have h1 : i < xs.length := by omega
    simp only [show (((i : Int) + 1) - 1).toNat = i by omega, List.getElem?_eq_getElem h1]
    constructor
    · exact fun q => q i _ rfl (List.getElem?_eq_getElem h1)
    · rintro rfl j y h2 h3; obtain rfl : j = i := by omega
      rw [List.getElem?_eq_getElem h1] at h3; cases h3; rfl
theorem one_iff {p n : O} {fl} {s : St O S} {r} : OneSays fns W p n fl s r ↔ r = one_ W p n fl s := by
  unfold OneSays one_; by_cases h : W.kind n = .str
  · rw [way_t h, ite_eq_left h, then_iff]; rcases W.ptr .newArena s with ⟨_ | a, s⟩ <;> simp only [ask]
    simp only [fns]; rcases parseOne_ W p n fl a s with ⟨⟨k, _ | ⟨m, x⟩⟩, s⟩
    · simp
    · dsimp only; rw [pair_s, then_iff]
      rcases W.ptr .main s with ⟨_ | mm, s⟩
      · simp [ask]
      simp only [ask]
      generalize runMod_ W.toWorld m n (some (W.dictOf mm)) (some (W.dictOf mm)) fl a (some x) 1 s = v; rcases v with ⟨_ | o, s⟩
      · simp only [reduceCtorEq, exists_false, false_imp_iff, true_and, true_imp_iff]
        generalize does W.toWorld (.free a) s = s; rcases h : s.exc with _ | e
        · simp
        · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
          by_cases h1 : is (· = .syntaxError) W.isSyntaxError e = true
          · rw [way_t h1]; simp [h1, text_iff]
          · rw [way_f h1]; simp [h1]; rw [← h]
      · simp
  · rw [way_f h, ite_eq_right h]
theorem printed_iff {A : Type} {a : A} {s : St O S} {r} : Printed W a s r ↔ r = printed W a s := by unfold Printed printed; rcases W.print s with ⟨_ | _, s⟩ <;> simp
theorem object_iff {p n : O} {fl} {s : St O S} {r} : ObjectSays W (one_ W p n fl s) r ↔ r = oneObject_ W p n fl s := by
  unfold ObjectSays oneObject_; rcases one_ W p n fl s with ⟨k | _ | _, s⟩
  · by_cases h : k = -1
    · subst h; rcases h : W.print s with ⟨_ | _, t⟩ <;> simp [andThen, printed, h]
    · simp [andThen, h]
  · simp [andThen]
  · simp [andThen]
theorem told_iff {c : Option (Res (Option O) × St O S)} {x} : Told W c x ↔ x = told_ W c := by
  unfold Told told_; rcases c with _ | ⟨(_ | o) | _ | _, s⟩ <;> simp [andThen, printed_iff]

theorem rounds_done {p n : O} {k} {s : St O S} {r} (h : Rounds W (one_ W p n true) k s r) : rounds_ W p n k s = some r := by
  induction h with
  | eof h => rw [rounds_, h]; simp [eof]
  | ends h => rw [rounds_, h]
  | crash h => rw [rounds_, h]
  | memory h h1 h2 h3 => rw [rounds_, h]; simp [h1, h2, is, show 16 < _ + 1 from Nat.lt_succ_of_le h3]
  | exit h h1 h2 h3 h4 => rw [rounds_, h]; simp only [↓reduceIte, h1]; rw [ite_eq_right (by simpa [is, Nat.lt_succ_iff] using h2), ite_eq_left ⟨h3, h4⟩]
  | over h h1 h2 h3 h4 => rw [rounds_, h]; simp only [↓reduceIte, h1]; rw [ite_eq_right (fun q => h2 ⟨q.1, by omega⟩), ite_eq_right h3, h4]
  | again h h1 h2 h3 h4 _ i => rw [rounds_, h]; simp only [↓reduceIte, h1]; rw [ite_eq_right (fun q => h2 ⟨q.1, by omega⟩), ite_eq_right h3, h4]; exact i
  | @fine k s s' n r h h1 h2 _ i =>
    rw [rounds_, h]; simp only [eof, h1, ite_false]
    have : (if n = -1 then s'.exc else none) = none := by split <;> simp_all
    rw [this]; exact i
theorem rounds_from {p n : O} : ∀ k (s : St O S) r, rounds_ W p n k s = some r → Rounds W (one_ W p n true) k s r := by
  apply rounds_.partial_correctness
  intro f ih k s r h
  rcases h0 : one_ W p n true s with ⟨m | _ | _, t⟩ <;> rw [h0] at h <;> simp only at h
  · rcases h1 : (if m = -1 then t.exc else none) with _ | e <;> rw [h1] at h <;> simp only at h
    · have h2 : m = -1 → t.exc = none := fun q => by simpa [q] using h1
      split at h
      · rename_i h3; cases h; exact .eof (by rw [h0, h3]; rfl)
      · rename_i h3; exact .fine h0 h3 h2 (ih _ _ _ h)
    · obtain ⟨rfl, h2⟩ : m = -1 ∧ t.exc = some e := by split at h1 <;> simp_all
      split at h
      · rename_i h3; cases h; cases e with
        | new c x => simp [is] at h3
        | obj e => exact .memory h0 h2 h3.1 (by omega)
      · rename_i h3
        have h3' : ¬(is (fun _ => false) W.isMemoryError e = true ∧ 16 ≤ k) := fun q => h3 ⟨q.1, by omega⟩
        split at h
        · rename_i h4; cases h; cases e with
          | new c x => simp [is] at h4
          | obj e => exact .exit h0 h2 h3' h4.1 h4.2
        · rename_i h4
          rcases h5 : W.print t with ⟨_ | _, t2⟩ <;> rw [h5] at h <;> simp only at h
          · cases h; exact .over h0 h2 h3' h4 h5
          · exact .again h0 h2 h3' h4 h5 (ih _ _ _ h)
  · cases h; exact .ends h0
  · cases h; exact .crash h0
theorem rounds_iff {p n : O} {k} {s : St O S} {r} : rounds_ W p n k s = some r ↔ Rounds W (one_ W p n true) k s r := ⟨rounds_from _ _ _, rounds_done⟩
theorem same_opt {A : Type} {x y : Option A} (h : ∀ r, x = some r ↔ y = some r) : x = y := by
  rcases y with _ | y
  · rcases x with _ | x
    · rfl
    · exact ((h x).1 rfl).symm
  · exact (h y).2 rfl
theorem set_iff {n d : Str} {s : St O S} {P : Prop} {f g : St O S → Prop} : PromptSet W n d s f g ↔ withPrompt_ W n d f g s := by
  unfold PromptSet withPrompt_; simp only [look_iff, then_iff, after_iff]
theorem with_eq {B : Type} {n d : Str} {s : St O S} {x : B} {f g : St O S → B} : withPrompt_ W n d (fun s => x = f s) (fun s => x = g s) s ↔ x = withPrompt_ W n d f g s := by
  unfold withPrompt_ found ask below; dsimp only
  rcases W.look (.sys n) s with ⟨_ | _ | a, s⟩ <;> simp only
  rcases W.ptr (.lit d) s with ⟨_ | v, s⟩ <;> simp only <;> split <;> rfl
theorem loop_iff {p n : O} {fl} {s : St O S} {x} : LoopSays fns W p n fl s x ↔ x = loop_ W p n fl s := by
  have h : ∀ s : St O S, Way (fl = true) (∀ r, x = some r ↔ Rounds W (fns.one W p n true) 0 s r)
      (∀ r, x = some r ↔ ∃ q, Rounds W (fns.one W p n true) 0 { s with flags := 0 } q ∧ r = (q.1, { q.2 with flags := s.flags })) ↔
      x = if fl then rounds_ W p n 0 s else (rounds_ W p n 0 { s with flags := 0 }).map fun r => (r.1, { r.2 with flags := s.flags }) := fun s => by
    cases fl
    · rw [way_f (by simp)]; simp only [Bool.false_eq_true, ite_false]
      have : ∀ r, (∃ q, Rounds W (fns.one W p n true) 0 { s with flags := 0 } q ∧ r = (q.1, { q.2 with flags := s.flags })) ↔ (rounds_ W p n 0 { s with flags := 0 }).map (fun r => (r.1, { r.2 with flags := s.flags })) = some r := fun r => by
        simp only [Option.map_eq_some_iff, rounds_iff, fns]; exact ⟨fun ⟨q, a, b⟩ => ⟨q, a, b.symm⟩, fun ⟨q, a, b⟩ => ⟨q, a, b.symm⟩⟩
      simp only [this]; exact ⟨same_opt, fun h r => by rw [h]⟩
    · rw [way_t rfl]; simp only [ite_true, fns, ← rounds_iff]; exact ⟨same_opt, fun h r => by rw [h]⟩
  unfold LoopSays loop_ loopBy; simp only [h, set_iff (P := True), with_eq]
theorem any_iff {p : O} {n c fl} {s : St O S} {x} : AnySays fns W p n c fl s x ↔ x = any_ W p n c fl s := by
  unfold AnySays any_; dsimp only
  have h : ∀ n (s : St O S), (((W.interactive p n s).1 = true → (fns.loop W p n fl (W.interactive p n s).2 = none → x = none) ∧ (∀ t, fns.loop W p n fl (W.interactive p n s).2 = some (.ends, t) → x = some (.ends, t)) ∧
      (∀ t, fns.loop W p n fl (W.interactive p n s).2 = some (.crash, t) → x = some (.crash, t)) ∧ ∀ o t, fns.loop W p n fl (W.interactive p n s).2 = some (.gives o, t) → Way (c = 0) (x = some (.gives o, t)) (x = some (.gives o, does W.toWorld (.fclose p) t))) ∧
      ((W.interactive p n s).1 = false → x = some (.gives (simpleFile_ W.toWorld p n c fl (W.interactive p n s).2).1, (simpleFile_ W.toWorld p n c fl (W.interactive p n s).2).2))) ↔
      x = (match W.interactive p n s with
        | (true, s) => (loop_ W p n fl s).map fun r => andThen r fun o s => (.gives o, if c = 0 then s else does W.toWorld (.fclose p) s)
        | (false, s) => let r := simpleFile_ W.toWorld p n c fl s; some (.gives r.1, r.2)) := fun n s => by
    rcases W.interactive p n s with ⟨_ | _, s⟩
    · simp
    · simp only [true_imp_iff, reduceCtorEq, false_imp_iff, and_true, fns]
      rcases loop_ W p n fl s with _ | ⟨o | _ | _, t⟩ <;> simp [andThen]
      by_cases h : c = 0 <;> simp [Way, h]
  rcases n with _ | n
  · rw [opt_n, then_iff]; rcases W.ptr (.lit (u "???")) s with ⟨_ | n, s⟩
    · exact Iff.rfl
    · exact h n s
  · rw [opt_s]; exact h n s
end

theorem law : Law fns where
  parseOne _ _ _ _ _ _ := parse_iff.2 rfl
  one _ _ _ _ _ := one_iff.2 rfl
  oneObject _ _ _ _ _ := object_iff.2 rfl
  oneFlags W p c fl s := by rw [then_iff]; simp only [fns, oneFlags_, printed_iff]; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩ <;> rfl
  loop _ _ _ _ _ := loop_iff.2 rfl
  loopFlags W p c fl s := by rw [then_iff]; simp only [fns, loopFlags_]; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩ <;> simp [ask, printed_iff, told_iff]
  any _ _ _ _ _ _ := any_iff.2 rfl
  anyEx W p c x fl s := by
    rcases c with _ | c
    · simp [fns, anyEx_, told_iff]
    · simp only [opt_s, then_iff, fns, anyEx_]; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩ <;> simp [ask, printed_iff, told_iff]
  anyFile _ _ _ _ := rfl
  anyClose _ _ _ _ _ := rfl
  anyFlags _ _ _ _ _ := rfl
  oneShort _ _ _ _ := rfl
  loopShort _ _ _ _ := rfl

section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem parseOne_det (p n : O) (fl a) (s : St O S) : F.parseOne W p n fl a s = parseOne_ W p n fl a s := parse_iff.1 (q.parseOne W p n fl a s)
theorem one_det (p n : O) (fl) (s : St O S) : F.one W p n fl s = one_ W p n fl s := by
  apply one_iff.1; have h := q.one W p n fl s; unfold OneSays at h ⊢; simpa only [parseOne_det q, fns] using h
theorem oneObject_det (p n : O) (fl) (s : St O S) : F.oneObject W p n fl s = oneObject_ W p n fl s := by
  have h := q.oneObject W p n fl s; rw [one_det q] at h; exact object_iff.1 h
theorem oneFlags_det (p c : O) (fl) (s : St O S) : F.oneFlags W p c fl s = oneFlags_ W p c fl s := by
  have h := q.oneFlags W p c fl s; simp only [then_iff, printed_iff, oneObject_det q] at h; unfold oneFlags_; revert h; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩ <;> exact id
theorem loop_det (p n : O) (fl) (s : St O S) : F.loop W p n fl s = loop_ W p n fl s := by
  apply loop_iff.1; have h := q.loop W p n fl s; unfold LoopSays at h ⊢
  have e : F.one W p n true = fns.one W p n true := funext fun s => one_det q W p n true s
  rw [e] at h; exact h
theorem loopFlags_det (p c : O) (fl) (s : St O S) : F.loopFlags W p c fl s = loopFlags_ W p c fl s := by
  have h := q.loopFlags W p c fl s; simp only [then_iff, told_iff, loop_det q] at h; unfold loopFlags_; revert h; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩
  · rintro ⟨r, h1, h2⟩; rw [h1, printed_iff.1 h2]; rfl
  · exact id
theorem any_det (p : O) (n c fl) (s : St O S) : F.any W p n c fl s = any_ W p n c fl s := by
  apply any_iff.1; have h := q.any W p n c fl s; unfold AnySays at h ⊢; simpa only [loop_det q, fns] using h
theorem anyEx_det (p : O) (c x fl) (s : St O S) : F.anyEx W p c x fl s = anyEx_ W p c x fl s := by
  have h := q.anyEx W p c x fl s; unfold anyEx_; rcases c with _ | c
  · rw [opt_n, told_iff, any_det q] at h; exact h
  · rw [opt_s] at h; simp only [then_iff, told_iff, any_det q] at h; show _ = ask (W.ptr (.decode c) s) (fun s => some (printed W (-1) s)) fun n s => told_ W (any_ W p (some n) x fl s)
    revert h; rcases W.ptr (.decode c) s with ⟨_ | n, s⟩
    · rintro ⟨r, h1, h2⟩; rw [h1, printed_iff.1 h2]; rfl
    · exact id
theorem anyFile_det (p : O) (c) (s : St O S) : F.anyFile W p c s = anyFile_ W p c s := (q.anyFile W p c s).trans (anyEx_det q W _ _ _ _ _)
theorem anyClose_det (p : O) (c x) (s : St O S) : F.anyClose W p c x s = anyClose_ W p c x s := (q.anyClose W p c x s).trans (anyEx_det q W _ _ _ _ _)
theorem anyFlags_det (p : O) (c fl) (s : St O S) : F.anyFlags W p c fl s = anyFlags_ W p c fl s := (q.anyFlags W p c fl s).trans (anyEx_det q W _ _ _ _ _)
theorem oneShort_det (p c : O) (s : St O S) : F.oneShort W p c s = oneShort_ W p c s := (q.oneShort W p c s).trans (oneFlags_det q W _ _ _ _)
theorem loopShort_det (p c : O) (s : St O S) : F.loopShort W p c s = loopShort_ W p c s := (q.loopShort W p c s).trans (loopFlags_det q W _ _ _ _)
end
end PyLean.CoreLibs.Rin
