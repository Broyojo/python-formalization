import PyLean.ImportSys.MetaFix3

/-!
Fourth-round properties of `importlib.metadata` (CPython 3.15.2), closing what the third review
(`coverage/review/Lib__importlib__metadata__*.tsv`, commit e3953dc3) found hollow: the whole
grammar of `EntryPoint.pattern` (every position of `$`), and `unique_everseen` as the lazy
generator it is (state per `next()`, re-entrancy). Each statement was run on 3.15.2.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `unique_everseen`: the generator -/

/-- `unique_everseen(iterable, key)` (`_itertools.py:5-20`) as a generator, its state at a lawful
lens `L`. Creating it runs nothing: the state is "ready, not entered" (1). While a `next()` of it
runs, another is `ValueError('generator already executing')` with nothing changed (2); once
finished, `next()` is the end (3). The first `next()` enters the body and calls `iter(iterable)`
there (not before: `unique_everseen(None)` is created without error), then runs to the first
`yield`, the outcome as in `ItertoolsRules` 1 (4). Laziness: without a key, the first `next()`
on a source whose first item is new reads exactly ONE item: `next(unique_everseen(count()))` is `0`
with the source advanced once and the generator suspended with `seen = {0}` (5); with a key, a
resumed `next()` whose source item has a new key returns it after one `next`, one `key` call, one
membership test and one `add` (6). So the first `k` outputs depend only on the source items up to
the `k`-th new one (an infinite source is fine). A `key` that calls `next()` on the generator
itself gets `ValueError('generator already executing')`, which propagates, and the generator is
then finished: the next `next()` is the end (7). Smoke on 3.15.2: `next(unique_everseen(src))`
for a logging `count()` gives `0` after one source `next`, the second `1` after two; creating
`unique_everseen(None)` raises nothing, its first `next()` is `TypeError`; `g =
unique_everseen([1, 2], key=lambda x: next(g))`: `next(g)` is `ValueError generator already
executing`, then `list(g)` is `[]`; an `__iter__` raising `StopIteration` is `RuntimeError`. -/
def UeGenRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (L : Lens S (UeSt O)), L.Lawful →
  (∀ s : S, ueCreate L s = (L.set s { gen := .ready, frame := none }, .ok ())) ∧
  (∀ key iterable fuel (s : S) fr, L.get s = { gen := .running, frame := fr } →
    ueNext d M L key iterable fuel s = (s, .error (mkE "ValueError" "generator already executing"))) ∧
  (∀ key iterable fuel (s : S) fr, L.get s = { gen := .done, frame := fr } → ueNext d M L key iterable fuel s = (s, .ok none)) ∧
  (∀ key iterable fuel (s s1 s2 : S) it r, L.get s = { gen := .ready, frame := none } →
    d.iter iterable (L.set s { gen := .running, frame := none }) = (s1, .ok it) →
    ueRun d M key it fuel [] s1 = (s2, r) →
    ueNext d M L key iterable fuel s = (match r with
      | .error e => (L.set s2 { gen := .done, frame := none }, .error (pep479 e))
      | .ok none => (L.set s2 { gen := .done, frame := none }, .ok none)
      | .ok (some (x, seen1)) => (L.set s2 { gen := .ready, frame := some (it, seen1) }, .ok (some x)))) ∧
  (∀ iterable n (s s1 s2 s3 s4 : S) it x seen1, L.get s = { gen := .ready, frame := none } →
    d.iter iterable (L.set s { gen := .running, frame := none }) = (s1, .ok it) →
    d.next it s1 = (s2, .ok (some x)) → M.setHas [] x s2 = (s3, .ok false) → M.setAdd [] x s3 = (s4, .ok seen1) →
    ueNext d M L .none iterable (n + 1) s = (L.set s4 { gen := .ready, frame := some (it, seen1) }, .ok (some x))) ∧
  (∀ k iterable n (s s1 s2 s3 s4 : S) it seen x kv seen1, k ≠ .none → L.get s = { gen := .ready, frame := some (it, seen) } →
    d.next it (L.set s { gen := .running, frame := some (it, seen) }) = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .ok false) → M.setAdd seen kv s3 = (s4, .ok seen1) →
    ueNext d M L k iterable (n + 1) s = (L.set s4 { gen := .ready, frame := some (it, seen1) }, .ok (some x))) ∧
  (∀ k iterable n (s s1 : S) it seen x, k ≠ .none → L.get s = { gen := .ready, frame := some (it, seen) } →
    d.next it (L.set s { gen := .running, frame := some (it, seen) }) = (s1, .ok (some x)) →
    L.get s1 = L.get (L.set s { gen := .running, frame := some (it, seen) }) →
    (∀ t, d.call k [x] [] t = (match ueNext d M L k iterable (n + 1) t with
      | (t1, .error e) => (t1, .error e)
      | (t1, .ok _) => (t1, .ok .none))) →
    ueNext d M L k iterable (n + 1) s =
      (L.set s1 { gen := .done, frame := none }, .error (mkE "ValueError" "generator already executing")) ∧
    ueNext d M L k iterable (n + 1) (L.set s1 { gen := .done, frame := none }) =
      (L.set s1 { gen := .done, frame := none }, .ok none))

theorem ueGenRules_proven : UeGenRules (S := S) (O := O) := by
  intro d M L hL
  obtain ⟨gs, ss⟩ := hL
  refine ⟨fun s => rfl,
    fun key iterable fuel s fr hs => by simp [ueNext, rdL, hs],
    fun key iterable fuel s fr hs => by simp [ueNext, rdL, hs],
    fun key iterable fuel s s1 s2 it r hs h h2 => ?_,
    fun iterable n s s1 s2 s3 s4 it x seen1 hs h h2 h3 h4 => ?_,
    fun k iterable n s s1 s2 s3 s4 it seen x kv seen1 hk hs h h2 h3 h4 => ?_,
    fun k iterable n s s1 it seen x hk hs h hg hcb => ?_⟩
  · rcases r with e | _ | ⟨x, seen1⟩ <;> simp [ueNext, rdL, wrL, tryRL, hs, h, h2]
  · simp [ueNext, rdL, wrL, tryRL, hs, h, ueRun, pyNext, catchC, ffNext, h2, h3, h4]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueNext, rdL, wrL, tryRL, hs, h, ueRun, pyNext, catchC, h2, h3, h4]
  · have hrun : (L.get s1).gen = .running := by rw [hg, gs]
    have hin : ueNext d M L k iterable (n + 1) s1 = (s1, .error (mkE "ValueError" "generator already executing")) := by
      simp [ueNext, rdL, hrun]
    have hc : d.call k [x] [] s1 = (s1, .error (mkE "ValueError" "generator already executing")) := by
      rw [hcb s1, hin]
    have hfirst : ueNext d M L k iterable (n + 1) s =
        (L.set s1 { gen := .done, frame := none }, .error (mkE "ValueError" "generator already executing")) := by
      cases k with
      | none => exact absurd rfl hk
      | _ => simp [ueNext, rdL, wrL, tryRL, hs, h, ueRun, pyNext, catchC, hc, pep479, PE.isA, mkE, mroOf]
    refine ⟨hfirst, ?_⟩
    simp [ueNext, rdL, gs]

/-! ### `EntryPoint.pattern`: the whole grammar -/

/-- The attribute part of the pattern, `(:\s*(?P<attr>[\w.]+)\s*)?`, as `epParse` computes it
from the text after the module and its whitespace. -/
def epAttrPart (r2 : UStr) : Option (UStr × UStr) :=
  match r2 with
  | 58 :: t =>
    let t1 := t.dropWhile isSp
    let a := t1.takeWhile isWC
    if a = [] then none else some (a, (t1.dropWhile isWC).dropWhile isSp)
  | _ => none

/-- The rest of `epParse` after the module. -/
def epTail (m r2 : UStr) : Option (UStr × Option UStr × Option UStr) :=
  match epAttrPart r2 with
  | some (a, r3) =>
    match extrasEnd r3 with
    | some ex => some (m, some a, ex)
    | none => none
  | none =>
    match extrasEnd r2 with
    | some ex => some (m, none, ex)
    | none => none

theorem mf4_epParse_eq (s : UStr) :
    epParse s = if s.takeWhile isWC = [] then none else epTail (s.takeWhile isWC) ((s.dropWhile isWC).dropWhile isSp) := by
  unfold epParse epTail epAttrPart; rfl

/-- The attribute group: absent, or `:`, whitespace, the attribute (a non-empty `[\w.]` run),
whitespace. -/
def epAttrOk : Option UStr → UStr → Prop
  | none, A => A = []
  | some a, A => ∃ w2 w3, A = 58 :: (w2 ++ (a ++ w3)) ∧ a ≠ [] ∧ (∀ c ∈ a, isWC c = true) ∧
      (∀ c ∈ w2, isSp c = true) ∧ (∀ c ∈ w3, isSp c = true)

/-- The extras group and the end: nothing, or `[`, a text without `\n`, `]`, whitespace to the
end (`\s*$`: `$` at the end or before a final `\n`, which `\s*` can always take). -/
def epExtrasOk : Option UStr → UStr → Prop
  | none, E => E = []
  | some e, E => ∃ x w4, e = 91 :: (x ++ [93]) ∧ E = 91 :: (x ++ 93 :: w4) ∧ 10 ∉ x ∧ (∀ c ∈ w4, isSp c = true)

/-- The language of `EntryPoint.pattern` with its groups: `s` is the module (a non-empty `[\w.]`
run), whitespace, the attribute group, the extras group, and nothing else. -/
def epLang (s : UStr) (r : UStr × Option UStr × Option UStr) : Prop :=
  ∃ w1 A E, s = r.1 ++ (w1 ++ (A ++ E)) ∧ r.1 ≠ [] ∧ (∀ c ∈ r.1, isWC c = true) ∧
    (∀ c ∈ w1, isSp c = true) ∧ epAttrOk r.2.1 A ∧ epExtrasOk r.2.2 E

theorem mf4_tw_all (p : Nat → Bool) : ∀ (l : UStr), ∀ c ∈ l.takeWhile p, p c = true
  | [] => by simp
  | x :: xs => by
    intro c hc
    by_cases hx : p x = true
    · simp only [List.takeWhile, hx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hx
      · exact mf4_tw_all p xs c hc
    · simp [List.takeWhile, hx] at hc

theorem mf4_dw_head (p : Nat → Bool) : ∀ (l : UStr) c r, l.dropWhile p = c :: r → p c = false
  | [], c, r, h => by simp at h
  | x :: xs, c, r, h => by
    by_cases hx : p x = true
    · simp only [List.dropWhile, hx] at h
      exact mf4_dw_head p xs c r h
    · simp only [List.dropWhile, hx] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using hx

theorem mf4_dw_nohead (p : Nat → Bool) (l : UStr) (h : ∀ c r, l = c :: r → p c = false) : l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons c r => simp [List.dropWhile, h c r rfl]

theorem mf4_lastCloseAux_inv : ∀ (l : UStr) (i : Nat) (b : Option Nat) (e : Nat), lastCloseAux l i b = some e →
    b = some e ∨ ∃ x w, l = x ++ 93 :: w ∧ e = i + x.length ∧ 10 ∉ x ∧ ∀ c ∈ w, isSp c = true
  | [], i, b, e, h => Or.inl (by simpa [lastCloseAux] using h)
  | c :: cs, i, b, e, h => by
    unfold lastCloseAux at h
    by_cases h10 : c = 10
    · rw [if_pos h10] at h; exact Or.inl h
    · rw [if_neg h10] at h
      rcases mf4_lastCloseAux_inv cs (i + 1) _ e h with h1 | ⟨x, w, rfl, rfl, hx, hw⟩
      · by_cases hc : c = 93 ∧ cs.all isSp = true
        · rw [if_pos hc] at h1
          have hie := Option.some.inj h1
          right
          refine ⟨[], cs, by rw [hc.1]; rfl, by simp [hie], by simp, fun c' hc' => ?_⟩
          have h2 := hc.2
          rw [List.all_eq_true] at h2
          exact h2 c' hc'
        · rw [if_neg hc] at h1; exact Or.inl h1
      · right
        refine ⟨c :: x, w, by simp, by simp only [List.length_cons]; omega, fun hm => ?_, hw⟩
        rcases List.mem_cons.mp hm with h' | h'
        · exact h10 h'.symm
        · exact hx h'

theorem mf4_lastClose_inv (t : UStr) (e : Nat) (h : lastClose t = some e) :
    ∃ x w, t = x ++ 93 :: w ∧ e = x.length ∧ 10 ∉ x ∧ ∀ c ∈ w, isSp c = true := by
  unfold lastClose at h
  rcases mf4_lastCloseAux_inv t 0 none e h with h1 | ⟨x, w, h2, h3, hx, hw⟩
  · cases h1
  · exact ⟨x, w, h2, by simpa using h3, hx, hw⟩

theorem mf4_take_close : ∀ (x w : UStr), (x ++ 93 :: w).take (x.length + 1) = x ++ [93]
  | [], w => by simp
  | c :: cs, w => by simp [mf4_take_close cs w]

theorem mf4_extrasEnd_inv (r : UStr) (ex : Option UStr) (h : extrasEnd r = some ex)
    (hr : ∀ c t, r = c :: t → isSp c = false) : epExtrasOk ex r := by
  unfold extrasEnd at h
  split at h
  · rename_i t
    cases hl : lastClose t with
    | none => simp [hl, dollarOk] at h
    | some e =>
      simp only [hl] at h
      obtain ⟨x, w, rfl, rfl, hx, hw⟩ := mf4_lastClose_inv t e hl
      have h' := Option.some.inj h
      subst h'
      exact ⟨x, w, by rw [mf4_take_close], rfl, hx, hw⟩
  · cases r with
    | nil =>
      simp [dollarOk] at h
      subst h
      rfl
    | cons c t =>
      have hc := hr c t rfl
      by_cases hd : dollarOk (c :: t) = true
      · simp [dollarOk] at hd
        obtain ⟨rfl, rfl⟩ := hd
        simp [isSp_10] at hc
      · simp [hd] at h

theorem mf4_extrasEnd_ok (ex : Option UStr) (E : UStr) (h : epExtrasOk ex E) : extrasEnd E = some ex := by
  cases ex with
  | none =>
    have h' : E = [] := h
    subst h'
    simp [extrasEnd, dollarOk]
  | some e =>
    obtain ⟨x, w, rfl, rfl, hx, hw⟩ := h
    have hlc : lastClose (x ++ 93 :: w) = some x.length := by
      unfold lastClose; rw [lastCloseAux_close x w 0 none hx hw]; simp
    simp only [extrasEnd, hlc, mf4_take_close]

theorem mf4_attr_some (r2 a r3 : UStr) (h : epAttrPart r2 = some (a, r3)) :
    ∃ w2 w3, r2 = 58 :: (w2 ++ (a ++ (w3 ++ r3))) ∧ a ≠ [] ∧ (∀ c ∈ a, isWC c = true) ∧
      (∀ c ∈ w2, isSp c = true) ∧ (∀ c ∈ w3, isSp c = true) ∧ (∀ c t, r3 = c :: t → isSp c = false) := by
  unfold epAttrPart at h
  split at h
  · rename_i t
    dsimp only at h
    by_cases ha : (t.dropWhile isSp).takeWhile isWC = []
    · rw [if_pos ha] at h; cases h
    · rw [if_neg ha] at h
      have h' := Option.some.inj h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨t.takeWhile isSp, ((t.dropWhile isSp).dropWhile isWC).takeWhile isSp, ?_, ha,
        mf4_tw_all _ _, mf4_tw_all _ _, mf4_tw_all _ _, mf4_dw_head _ _⟩
      simp only [List.takeWhile_append_dropWhile]
  · cases h

theorem mf4_attr_none58 (t : UStr) (ex : Option UStr) : extrasEnd (58 :: t) ≠ some ex := by
  simp [extrasEnd, dollarOk]

/-- Soundness: every match `epParse` reports is a parse in the grammar. -/
theorem mf4_epParse_sound (s : UStr) (r : UStr × Option UStr × Option UStr) (h : epParse s = some r) : epLang s r := by
  have e1 := List.takeWhile_append_dropWhile (p := isWC) (l := s)
  have e2 := List.takeWhile_append_dropWhile (p := isSp) (l := s.dropWhile isWC)
  have hm := mf4_tw_all isWC s
  have hw1 := mf4_tw_all isSp (s.dropWhile isWC)
  have hr2 := mf4_dw_head isSp (s.dropWhile isWC)
  rw [mf4_epParse_eq] at h
  generalize s.takeWhile isWC = m at h e1 hm
  generalize (s.dropWhile isWC).takeWhile isSp = w1 at e2 hw1
  generalize (s.dropWhile isWC).dropWhile isSp = r2 at h e2 hr2
  generalize s.dropWhile isWC = rest at e1 e2
  subst e2
  subst e1
  by_cases hm0 : m = []
  · rw [if_pos hm0] at h; cases h
  rw [if_neg hm0] at h
  unfold epTail at h
  cases ha : epAttrPart r2 with
  | some p =>
    obtain ⟨a, r3⟩ := p
    rw [ha] at h
    dsimp only at h
    obtain ⟨w2, w3, rfl, ha0, haw, hw2, hw3, hr3⟩ := mf4_attr_some r2 a r3 ha
    cases he : extrasEnd r3 with
    | none => rw [he] at h; cases h
    | some ex =>
      rw [he] at h
      have h' := Option.some.inj h
      subst h'
      exact ⟨w1, 58 :: (w2 ++ (a ++ w3)), r3, by simp [List.append_assoc], hm0, hm, hw1,
        ⟨w2, w3, rfl, ha0, haw, hw2, hw3⟩, mf4_extrasEnd_inv r3 ex he hr3⟩
  | none =>
    rw [ha] at h
    dsimp only at h
    cases he : extrasEnd r2 with
    | none => rw [he] at h; cases h
    | some ex =>
      rw [he] at h
      have h' := Option.some.inj h
      subst h'
      exact ⟨w1, [], r2, by simp, hm0, hm, hw1, rfl, mf4_extrasEnd_inv r2 ex he hr2⟩

theorem mf4_epExtras_head (ex : Option UStr) (E : UStr) (h : epExtrasOk ex E) : ∀ c t, E = c :: t → c = 91 := by
  intro c t he
  cases ex with
  | none => have h' : E = [] := h; subst h'; cases he
  | some e =>
    obtain ⟨x, w, _, rfl, _, _⟩ := h
    simp at he
    exact he.1.symm

theorem mf4_epAttrPart_none (E : UStr) (h : ∀ c t, E = c :: t → c = 91) : epAttrPart E = none := by
  unfold epAttrPart
  split
  · rename_i t
    have := h 58 t rfl
    omega
  · rfl

/-- Completeness: every parse in the grammar is the match `epParse` reports. -/
theorem mf4_epParse_complete (s : UStr) (r : UStr × Option UStr × Option UStr) (h : epLang s r) : epParse s = some r := by
  obtain ⟨m, atr, ex⟩ := r
  obtain ⟨w1, A, E, rfl, hm0, hm, hw1, hA, hE⟩ := h
  have hEh := mf4_epExtras_head ex E hE
  have hAEh : ∀ c t, A ++ E = c :: t → c = 58 ∨ c = 91 := by
    intro c t hc
    cases atr with
    | none =>
      have h' : A = [] := hA
      subst h'
      exact Or.inr (hEh c t hc)
    | some a =>
      obtain ⟨w2, w3, rfl, _⟩ := hA
      simp at hc
      exact Or.inl hc.1.symm
  have hAEsp : ∀ c t, A ++ E = c :: t → isSp c = false := by
    intro c t hc
    rcases hAEh c t hc with rfl | rfl <;> decide
  have hwh : ∀ c t, w1 ++ (A ++ E) = c :: t → isWC c = false := by
    intro c t hc
    cases w1 with
    | nil =>
      rcases hAEh c t hc with rfl | rfl <;> decide
    | cons c' w' =>
      simp at hc
      rw [← hc.1]
      exact mf3_isSp_notWC c' (hw1 c' (by simp))
  have h1 : (m ++ (w1 ++ (A ++ E))).takeWhile isWC = m := mf3_takeWhile_app isWC m _ hm hwh
  have h2 : (m ++ (w1 ++ (A ++ E))).dropWhile isWC = w1 ++ (A ++ E) := by
    rw [mf3_dropWhile_app isWC m _ hm]; exact mf4_dw_nohead isWC _ hwh
  have h3 : (w1 ++ (A ++ E)).dropWhile isSp = A ++ E := by
    rw [mf3_dropWhile_app isSp w1 _ hw1]; exact mf4_dw_nohead isSp _ hAEsp
  have hEsp : ∀ c t, E = c :: t → isSp c = false := by
    intro c t hc; rw [hEh c t hc]; decide
  have hEwc : ∀ c t, E = c :: t → isWC c = false := by
    intro c t hc; rw [hEh c t hc]; decide
  rw [mf4_epParse_eq, h1, h2, h3, if_neg hm0]
  unfold epTail
  cases atr with
  | none =>
    have h' : A = [] := hA
    subst h'
    simp only [List.nil_append, mf4_epAttrPart_none E hEh, mf4_extrasEnd_ok ex E hE]
  | some a =>
    obtain ⟨w2, w3, rfl, ha0, haw, hw2, hw3⟩ := hA
    have hah : ∀ c t, a = c :: t → isSp c = false := by
      intro c t hc; exact isWC_not_sp c (haw c (by simp [hc]))
    have hw3E : ∀ c t, w3 ++ E = c :: t → isWC c = false := by
      intro c t hc
      cases w3 with
      | nil => exact hEwc c t hc
      | cons c' w' =>
        simp at hc
        rw [← hc.1]
        exact mf3_isSp_notWC c' (hw3 c' (by simp))
    have hp : epAttrPart (58 :: (w2 ++ (a ++ w3)) ++ E) = some (a, E) := by
      have k1 : (w2 ++ (a ++ (w3 ++ E))).dropWhile isSp = a ++ (w3 ++ E) := by
        rw [mf3_dropWhile_app isSp w2 _ hw2]
        exact mf4_dw_nohead isSp _ (fun c t hc => by
          cases a with
          | nil => exact absurd rfl ha0
          | cons c' a' => simp at hc; rw [← hc.1]; exact hah c' a' rfl)
      have k2 : (a ++ (w3 ++ E)).takeWhile isWC = a := mf3_takeWhile_app isWC a _ haw hw3E
      have k3 : (a ++ (w3 ++ E)).dropWhile isWC = w3 ++ E := by
        rw [mf3_dropWhile_app isWC a _ haw]; exact mf4_dw_nohead isWC _ hw3E
      have k4 : (w3 ++ E).dropWhile isSp = E := by
        rw [mf3_dropWhile_app isSp w3 _ hw3]; exact mf4_dw_nohead isSp _ hEsp
      simp only [epAttrPart, List.cons_append, List.append_assoc, k1, k2, k3, k4, if_neg ha0]
    rw [hp]
    simp only [mf4_extrasEnd_ok ex E hE]

/-- `EntryPoint.pattern.match(value)` (`__init__.py:187-191`, `re.match`, no flags) for every
`str` value: `epParse s = some (module, attr, extras)` exactly when `s` is the module (a non-empty
`[\w.]` run), whitespace, optionally `:` whitespace attribute whitespace, optionally `[` text
without `\n` `]` whitespace, and NOTHING after (1); so the groups are unique, and anything else
is no match (2): `'m:a!'` (a code point after the attribute that is neither whitespace nor `[`)
and `'m [x]y'` (text after the extras that is not whitespace) are no match, `'m:a [x]\n'` is
`('m', 'a', '[x]')`, `'m [a]\n]'` no match (3). `$` matches at the end or before a final `\n`, and
`\s*` can always take that `\n`, so "whitespace to the end" is the whole `$` behaviour at every
position. Smoke on 3.15.2: `re.match` of `EntryPoint.pattern` agrees with this grammar (decided by
brute force over every decomposition) on 28000 random strings over `m . : [ ] ! é x`, space, tab
and `\n` of length 0-6, the grammar giving one parse or none each time. -/
def EpGrammarRules : Prop :=
  (∀ s r, epParse s = some r ↔ epLang s r) ∧
  (∀ s, epParse s = none ↔ ∀ r, ¬ epLang s r) ∧
  (epParse (u "m:a!") = none ∧ epParse (u "m [x]y") = none ∧
    epParse (u "m:a [x]\n") = some (u "m", some (u "a"), some (u "[x]")) ∧ epParse (u "m [a]\n]") = none)

theorem epGrammarRules_proven : EpGrammarRules := by
  refine ⟨fun s r => ⟨mf4_epParse_sound s r, mf4_epParse_complete s r⟩, fun s => ⟨fun h r hl => ?_, fun h => ?_⟩, by decide⟩
  · rw [mf4_epParse_complete s r hl] at h; cases h
  · cases hp : epParse s with
    | none => rfl
    | some r => exact absurd (mf4_epParse_sound s r hp) (h r)

end PyLean.ImportSys.Meta
