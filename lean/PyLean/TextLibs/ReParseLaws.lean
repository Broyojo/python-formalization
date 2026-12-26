import PyLean.TextLibs.ReParseFuel
import PyLean.TextLibs.ReWidthProps

/-!
The laws of `_parse_sub`, `_parse` and `parse` (`Lib/re/_parser.py:452-509`, `:511-884`, `:962-987`), for
every pattern, state and environment, with no fuel left in them.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr)

set_option linter.unusedSimpArgs false

/-! ### Without fuel -/

/-- `_parse` with fuel for the rest of the text; more changes nothing (`seqR_eq`). -/
def seqR (E : Env) : SeqF := fun v n f sub s => seqN E (4 * (s.tk.dec.length - s.pos) + 1) v n f sub s
def altR (E : Env) : AltF := fun v n items s => altN E (4 * (s.tk.dec.length - s.pos) + 2) v n items s
def subR (E : Env) : SubF := fun v n s => subN E (4 * (s.tk.dec.length - s.pos) + 3) v n s
/-- The rest of a group. -/
def bodyR (E : Env) : BodyF := fun v n st hd s => bodyStep (seqR E) (subR E) v n st hd s

theorem le_ind {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n (h : m ≤ n), P n h → P (n + 1) (Nat.le_succ_of_le h)) : ∀ n (h : m ≤ n), P n h := by
  intro n h
  induction h with
  | refl => exact base
  | step h ih => exact succ _ h ih

theorem seqR_same (E : Env) {s : St} {i F : Nat} (h : At s.tk i) (hF : 4 * (s.tk.dec.length - i) + 1 ≤ F)
    (v : Bool) (n : Nat) (f : Bool) (sub : List Node) : Same s i (seqN E F v n f sub s) (seqR E v n f sub s) := by
  unfold seqR
  rw [pos_at h]
  induction F, hF using le_ind with
  | base => exact ⟨rfl, ((enough E _).1 v n f sub s i h (Nat.le_refl _)).2⟩
  | succ F hF ih =>
    have := (enough E F).1 v n f sub s i h hF
    exact ⟨this.1.symm.trans ih.1, fun r t e => this.2 r t (this.1.trans e)⟩

theorem altR_same (E : Env) {s : St} {i F : Nat} (h : At s.tk i) (hF : 4 * (s.tk.dec.length - i) + 2 ≤ F)
    (v : Bool) (n : Nat) (items : List (List Node)) : Same s i (altN E F v n items s) (altR E v n items s) := by
  unfold altR
  rw [pos_at h]
  induction F, hF using le_ind with
  | base => exact ⟨rfl, ((enough E _).2.1 v n items s i h (Nat.le_refl _)).2⟩
  | succ F hF ih =>
    have := (enough E F).2.1 v n items s i h hF
    exact ⟨this.1.symm.trans ih.1, fun r t e => this.2 r t (this.1.trans e)⟩

theorem subR_same (E : Env) {s : St} {i F : Nat} (h : At s.tk i) (hF : 4 * (s.tk.dec.length - i) + 3 ≤ F)
    (v : Bool) (n : Nat) : Same s i (subN E F v n s) (subR E v n s) := by
  unfold subR
  rw [pos_at h]
  induction F, hF using le_ind with
  | base => exact ⟨rfl, ((enough E _).2.2.1 v n s i h (Nat.le_refl _)).2⟩
  | succ F hF ih =>
    have := (enough E F).2.2.1 v n s i h hF
    exact ⟨this.1.symm.trans ih.1, fun r t e => this.2 r t (this.1.trans e)⟩

theorem bodyR_same (E : Env) {s : St} {i F : Nat} (h : At s.tk i) (hF : 4 * (s.tk.dec.length - i) + 4 ≤ F)
    (v : Bool) (n : Nat) (st : Int) (hd : Head) : Same s i (bodyN E F v n st hd s) (bodyR E v n st hd s) := by
  obtain ⟨F, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have hP : ∀ v n f sub t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec →
      Same t j (seqN E F v n f sub t) (seqR E v n f sub t) :=
    fun v n f sub t j ht hj hd => seqR_same E ht (by rw [hd]; omega) v n f sub
  have hS : ∀ v n t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec → Same t j (subN E F v n t) (subR E v n t) :=
    fun v n t j ht hj hd => subR_same E ht (by rw [hd]; omega) v n
  rw [body_step E F v n st hd h (fun v n f sub t k ht hk hd r s' e => (hP v n f sub t k ht hk hd).2 r s' e)
      (fun v n t k ht hk hd r s' e => (hS v n t k ht hk hd).2 r s' e)]
  exact bodyStep_same h hP hS v n st hd

/-! ### The steps determine the functions -/

/-- `P`, `S` and `A` take the steps of `_parse`, `_parse_sub` and its loop. -/
structure Steps (E : Env) (P : SeqF) (S : SubF) (A : AltF) : Prop where
  seq : ∀ v n f sub s i, At s.tk i → P v n f sub s = seqStep E P (bodyStep P S) v n f sub s i
  sub : ∀ v n s i, At s.tk i → S v n s = thenS (A v n [] s) fun items s => .ok (finishSub items, s)
  alt : ∀ v n items s i, At s.tk i → A v n items s = altStep P A v n items s

theorem seqR_step (E : Env) {s : St} {i : Nat} (h : At s.tk i) (v : Bool) (n : Nat) (f : Bool) (sub : List Node) :
    seqR E v n f sub s = seqStep E (seqR E) (bodyStep (seqR E) (subR E)) v n f sub s i := by
  rw [← (seqR_same E h (Nat.le_succ_of_le (Nat.le_refl _)) v n f sub).1, seq_step E _ v n f sub h]
  exact (seqStep_same E h
    (fun hin v n f sub t j ht hj hd => seqR_same E ht (by rw [hd]; omega) v n f sub)
    (fun hin v n st hd' t j ht hj hd => bodyR_same E ht (by rw [hd]; omega) v n st hd') v n f sub).1

theorem subR_step (E : Env) {s : St} {i : Nat} (h : At s.tk i) (v : Bool) (n : Nat) :
    subR E v n s = thenS (altR E v n [] s) fun items s => .ok (finishSub items, s) := by
  rw [← (subR_same E h (Nat.le_refl _) v n).1, sub_step, (altR_same E h (Nat.le_refl _) v n []).1]

theorem altR_step (E : Env) {s : St} {i : Nat} (h : At s.tk i) (v : Bool) (n : Nat) (items : List (List Node)) :
    altR E v n items s = altStep (seqR E) (altR E) v n items s := by
  rw [← (altR_same E h (Nat.le_refl _) v n items).1]
  have hP : ∀ v n f sub, Same s i (seqN E (4 * (s.tk.dec.length - i) + 1) v n f sub s) (seqR E v n f sub s) :=
    fun v n f sub => seqR_same E h (Nat.le_refl _) v n f sub
  rw [alt_step E _ v n items fun r s' e => (hP _ _ _ _).2 r s' e]
  exact (altStep_same h hP
    (fun hin v n items t j ht hj hd => altR_same E ht (by rw [hd]; omega) v n items) v n items).1

theorem steps_model (E : Env) : Steps E (seqR E) (subR E) (altR E) :=
  ⟨fun v n f sub _ _ h => seqR_step E h v n f sub, fun v n _ _ h => subR_step E h v n,
    fun v n items _ _ h => altR_step E h v n items⟩

theorem steps_unique {E : Env} {P : SeqF} {S : SubF} {A : AltF} (H : Steps E P S A) : ∀ F : Nat,
    (∀ v n f sub s i, At s.tk i → 4 * (s.tk.dec.length - i) + 1 ≤ F → Same s i (seqR E v n f sub s) (P v n f sub s)) ∧
    (∀ v n items s i, At s.tk i → 4 * (s.tk.dec.length - i) + 2 ≤ F → Same s i (altR E v n items s) (A v n items s)) ∧
    (∀ v n s i, At s.tk i → 4 * (s.tk.dec.length - i) + 3 ≤ F → Same s i (subR E v n s) (S v n s)) := by
  intro F
  induction F with
  | zero => exact ⟨fun _ _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ h => by omega⟩
  | succ F ih =>
    obtain ⟨iP, iA, iS⟩ := ih
    refine ⟨fun v n f sub s i h hF => ?_, fun v n items s i h hF => ?_, fun v n s i h hF => ?_⟩
    · rw [seqR_step E h, H.seq _ _ _ _ _ i h]
      exact seqStep_same E h
        (fun hin v n f sub t j ht hj hd => iP _ _ _ _ _ j ht (by rw [hd]; omega))
        (fun hin v n st hd' t j ht hj hd => bodyStep_same ht
          (fun v n f sub u k hu hk hd2 => iP _ _ _ _ _ k hu (by rw [hd2, hd]; omega))
          (fun v n u k hu hk hd2 => iS _ _ _ k hu (by rw [hd2, hd]; omega)) v n st hd') v n f sub
    · rw [altR_step E h, H.alt _ _ _ _ i h]
      exact altStep_same h (fun v n f sub => iP _ _ _ _ _ i h (by omega))
        (fun hin v n items t j ht hj hd => iA _ _ _ _ j ht (by rw [hd]; omega)) v n items
    · rw [subR_step E h, H.sub _ _ _ i h]
      exact (iA _ _ _ _ i h (by omega)).then fun r t j _ hj => Same.ok _ (Adv.refl hj.at)

/-! ### `_parse` -/

theorem unpackLoop_eq : ∀ (a b : List Node), unpackLoop a.length (a ++ b) = a.flatMap repeated ++ b := by
  intro a
  induction a using snoc_ind with
  | nil => intro b; rfl
  | snoc l y ih =>
    intro b
    rw [List.length_append, List.length_singleton, unpackLoop]
    have h1 : (l ++ [y] ++ b)[l.length]? = some y := by simp
    have h2 : (l ++ [y] ++ b).take l.length = l := by simp
    have h3 : (l ++ [y] ++ b).drop (l.length + 1) = b := by simp
    rw [h1, h2, h3]
    split
    · rename_i p heq
      cases heq
      rw [List.append_assoc, ih]; simp [repeated]
    · rename_i hne
      have : repeated y = [y] := by
        unfold repeated
        split
        · rename_i p; exact absurd rfl (hne p)
        · rfl
      rw [List.append_assoc, ih]; simp [this]

/-- `_parse(source, state, verbose, nested, first)`, `Lib/re/_parser.py:511-884`, for every text (`str` or
bytes), position, state and environment, and every `subpattern` read before. The first part says what the
loop does at a position (`seqStep`): stop at the end, at `|` and at `)`; in verbose mode skip whitespace and
comments; an escape; a character; a set (`charSetSpec`); a quantifier on the last item (`quantSpec`); `.`, `^`
and `$`; or a group, by what follows its `(` (`headSpec`) and then its contents (`bodyStep`), or global
flags, after which `verbose` is read again. Each warning and each exception has its text and position, in
the order of the source. The recursive calls are `_parse` and `_parse_sub` themselves, at a later position:
the second part says that reading never goes back. The third says that the model's fuel does not matter
from a bound linear in the text on; the fourth that no other functions take these steps, so they say
everything about the result; and the last that non-capturing groups without flags are replaced by
their contents when the loop stops. -/
def ParseSeqLaw : Prop :=
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) (s : St) (i : Nat), At s.tk i →
    seqR E verbose nested first sub s =
      seqStep E (seqR E) (bodyStep (seqR E) (subR E)) verbose nested first sub s i) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub r : List Node) (s s' : St) (i : Nat), At s.tk i →
    seqR E verbose nested first sub s = .ok (r, s') → ∃ j, i ≤ j ∧ At s'.tk j ∧ s'.tk = stand s.tk j) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) (s : St) (i fuel : Nat), At s.tk i →
    4 * (s.tk.dec.length - i) + 1 ≤ fuel →
    obsS (parseSeq E fuel verbose nested first sub s) = seqR E verbose nested first sub s) ∧
  (∀ (E : Env) (P : SeqF) (S : SubF) (A : AltF), Steps E P S A → ∀ verbose nested first sub s i, At s.tk i →
    P verbose nested first sub s = seqR E verbose nested first sub s) ∧
  (∀ sub, unpackGroups sub = sub.flatMap fun n => match n with
    | .subpattern none 0 0 p => p
    | n => [n])

theorem parseSeqLaw_proven : ParseSeqLaw := by
  refine ⟨fun E v n f sub s i h => seqR_step E h v n f sub, fun E v n f sub r s s' i h e => ?_,
    fun E v n f sub s i F h hF => ?_, fun E P S A H v n f sub s i h =>
      ((steps_unique H _).1 v n f sub s i h (Nat.le_refl _)).1.symm, fun sub => ?_⟩
  · obtain ⟨j, hj⟩ := (seqR_same E h (Nat.le_refl _) v n f sub).2 r s'
      ((seqR_same E h (Nat.le_refl _) v n f sub).1.trans e)
    exact ⟨j, hj.1, hj.at, hj.2.2⟩
  · exact (seqR_same E h hF v n f sub).1
  · have := unpackLoop_eq sub []
    rw [List.append_nil, List.append_nil] at this
    exact this

/-! ### `_parse_sub` -/

/-- What one alternative adds to a set: a character, or the members of a set that is not negated. -/
def setOf : List Node → Option (List SetItem)
  | [.literal c] => some [.literal c]
  | [.in_ av] => if av.head? = some .negate then none else some av
  | _ => none

/-- The alternatives left: a set when each one is a character or a set, else a `BRANCH`. -/
def restNode (alts : List (List Node)) : Node :=
  match alts.mapM setOf with
  | some sets => .in_ (uniq sets.flatten)
  | none => .branch alts

/-- The first `n` items of every alternative are those of the first one. -/
def Agree (first : List Node) (others : List (List Node)) (n : Nat) : Prop :=
  ∀ alt ∈ others, ∀ k < n, ∃ a b, alt[k]? = some a ∧ first[k]? = some b ∧ atomEq a b = true

theorem setLoop_eq : ∀ (alts : List (List Node)) (set : List SetItem),
    setLoop alts set = (alts.mapM setOf).map fun sets => set ++ sets.flatten := by
  intro alts
  induction alts with
  | nil => intro set; simp [setLoop]
  | cons a r ih =>
    intro set
    have key : ∀ x, setOf a = some x → setLoop (a :: r) set = setLoop r (set ++ x) →
        setLoop (a :: r) set = ((a :: r).mapM setOf).map fun sets => set ++ sets.flatten := by
      intro x h1 h2
      rw [h2, ih, List.mapM_cons, h1]
      cases r.mapM setOf <;> simp
    have key0 : setOf a = none → setLoop (a :: r) set = none →
        setLoop (a :: r) set = ((a :: r).mapM setOf).map fun sets => set ++ sets.flatten := by
      intro h1 h2; rw [h2, List.mapM_cons, h1]; rfl
    rcases a with _ | ⟨n, _ | ⟨m, t⟩⟩
    · exact key0 rfl (by simp [setLoop])
    · cases n with
      | literal c => exact key _ rfl (by simp [setLoop])
      | in_ av =>
        by_cases h : av.head? = some .negate
        · exact key0 (by simp [setOf, h]) (by simp [setLoop, h])
        · exact key av (by simp [setOf, h]) (by simp [setLoop, h])
      | _ => exact key0 rfl (by simp [setLoop])
    · exact key0 (by cases n <;> rfl) (by cases n <;> simp [setLoop])

theorem go_some (p : Node) : ∀ r : List (List Node),
    ((∀ alt ∈ r, ∃ a, alt[0]? = some a ∧ atomEq a p = true) ∧ commonHead.go (some p) r = some p) ∨
    (¬(∀ alt ∈ r, ∃ a, alt[0]? = some a ∧ atomEq a p = true) ∧ commonHead.go (some p) r = none) := by
  intro r
  induction r with
  | nil => left; exact ⟨by simp, rfl⟩
  | cons a r ih =>
    cases a with
    | nil => right; exact ⟨fun h => by simpa using h [] (by simp), rfl⟩
    | cons h t =>
      by_cases he : atomEq h p = true
      · have e : commonHead.go (some p) ((h :: t) :: r) = commonHead.go (some p) r := by
          simp [commonHead.go, he]
        rw [e]
        rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨?_, h2⟩
          intro alt ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨h, rfl, he⟩
          · exact h1 alt ha
        · right; exact ⟨fun hh => h1 fun alt ha => hh alt (by simp [ha]), h2⟩
      · right
        refine ⟨fun hh => ?_, by simp [commonHead.go, he]⟩
        obtain ⟨a, ha, hb⟩ := hh (h :: t) (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha; exact he hb

theorem prefixLoop_eq : ∀ (n : Nat) (first alt : List Node) (rest : List (List Node)) (sub : List Node),
    first.length < n → ∃ k, Agree first (alt :: rest) k ∧ ¬Agree first (alt :: rest) (k + 1) ∧
      prefixLoop n (first :: alt :: rest) sub = ((first :: alt :: rest).map (·.drop k), sub ++ first.take k) := by
  intro n
  induction n with
  | zero => intro first alt rest sub h; omega
  | succ n ih =>
    intro first alt rest sub h
    have stop : commonHead (first :: alt :: rest) = none → ¬Agree first (alt :: rest) 1 →
        ∃ k, Agree first (alt :: rest) k ∧ ¬Agree first (alt :: rest) (k + 1) ∧
          prefixLoop (n + 1) (first :: alt :: rest) sub = ((first :: alt :: rest).map (·.drop k), sub ++ first.take k) := by
      intro h1 h2
      refine ⟨0, fun _ _ k hk => by omega, h2, ?_⟩
      rw [prefixLoop, h1]; simp
    cases first with
    | nil =>
      refine stop rfl fun ha => ?_
      obtain ⟨a, b, _, hb, _⟩ := ha alt (by simp) 0 (by omega)
      simp at hb
    | cons p t =>
      have hgo : commonHead ((p :: t) :: alt :: rest) = commonHead.go (some p) (alt :: rest) := rfl
      rcases go_some p (alt :: rest) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hf : ∀ a ∈ alt :: rest, ∃ q u, a = q :: u ∧ atomEq q p = true := by
          intro a ha
          obtain ⟨q, hq, he⟩ := h1 a ha
          cases a with
          | nil => simp at hq
          | cons q' u => simp at hq; subst hq; exact ⟨q', u, rfl, he⟩
        obtain ⟨k, k1, k2, k3⟩ := ih t (alt.drop 1) (rest.map (·.drop 1)) (sub ++ [p]) (by simp at h; omega)
        have shift : ∀ m, Agree (p :: t) (alt :: rest) (m + 1) ↔ Agree t (alt.drop 1 :: rest.map (·.drop 1)) m := by
          intro m
          constructor
          · intro ha a hmem j hj
            have : ∃ a' ∈ alt :: rest, a = a'.drop 1 := by
              rcases List.mem_cons.1 hmem with rfl | hmem
              · exact ⟨alt, by simp, rfl⟩
              · obtain ⟨a', h', rfl⟩ := List.mem_map.1 hmem
                exact ⟨a', by simp [h'], rfl⟩
            obtain ⟨a', h', rfl⟩ := this
            obtain ⟨x, y, hx, hy, hxy⟩ := ha a' h' (j + 1) (by omega)
            refine ⟨x, y, ?_, by simpa using hy, hxy⟩
            rw [List.getElem?_drop, Nat.add_comm]; exact hx
          · intro ha a hmem j hj
            cases j with
            | zero =>
              obtain ⟨q, hq, he⟩ := h1 a hmem
              exact ⟨q, p, hq, rfl, he⟩
            | succ j =>
              have : a.drop 1 ∈ alt.drop 1 :: rest.map (·.drop 1) := by
                rcases List.mem_cons.1 hmem with rfl | hmem
                · simp
                · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, hmem, rfl⟩)
              obtain ⟨x, y, hx, hy, hxy⟩ := ha _ this j (by omega)
              rw [List.getElem?_drop, Nat.add_comm] at hx
              exact ⟨x, y, hx, by simpa using hy, hxy⟩
        refine ⟨k + 1, (shift k).2 k1, fun hh => k2 ((shift (k + 1)).1 hh), ?_⟩
        rw [prefixLoop, hgo, h2]
        simp only
        rw [show ((p :: t) :: alt :: rest).map (·.drop 1) = t :: alt.drop 1 :: rest.map (·.drop 1) from rfl, k3]
        simp [List.drop_drop, Nat.add_comm, Function.comp_def]
      · refine stop (hgo.trans h2) fun ha => h1 fun a hmem => ?_
        obtain ⟨x, y, hx, hy, hxy⟩ := ha a hmem 0 (by omega)
        simp at hy; subst hy
        exact ⟨x, hx, hxy⟩

/-- `_parse_sub(source, state, verbose, nested)`, `Lib/re/_parser.py:452-509`, for every text, position, state
and environment. The alternatives are read by `_parse`, one after each `|`: only the first one at the top
level may set global flags, and there `verbose` is read again from the state after each (`altStep`). One
alternative alone is the result. Of several, the longest common beginning comes first, then the rest of
each: as a set, in order and without repeats, when every rest is one character or one set that is not
negated, else as a `BRANCH`. The model's fuel does not matter from a bound linear in the text on, and no other
functions take these steps. -/
def ParseSubLaw : Prop :=
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i : Nat), At s.tk i →
    subR E verbose nested s = thenS (altR E verbose nested [] s) fun items s => .ok (finishSub items, s)) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (items : List (List Node)) (s : St) (i : Nat), At s.tk i →
    altR E verbose nested items s = altStep (seqR E) (altR E) verbose nested items s) ∧
  (∀ one, finishSub [one] = one) ∧
  (∀ first alt rest, ∃ n, Agree first (alt :: rest) n ∧ ¬Agree first (alt :: rest) (n + 1) ∧
    finishSub (first :: alt :: rest) = first.take n ++ [restNode ((first :: alt :: rest).map (·.drop n))]) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i fuel : Nat), At s.tk i →
    4 * (s.tk.dec.length - i) + 3 ≤ fuel → obsS (parseSub E fuel verbose nested s) = subR E verbose nested s) ∧
  (∀ (E : Env) (P : SeqF) (S : SubF) (A : AltF), Steps E P S A → ∀ verbose nested s i, At s.tk i →
    S verbose nested s = subR E verbose nested s)

theorem parseSubLaw_proven : ParseSubLaw := by
  refine ⟨fun E v n s i h => subR_step E h v n, fun E v n items s i h => altR_step E h v n items, fun _ => rfl,
    fun first alt rest => ?_, fun E v n s i F h hF => (subR_same E h hF v n).1, fun E P S A H v n s i h =>
      ((steps_unique H _).2.2 v n s i h (Nat.le_refl _)).1.symm⟩
  · obtain ⟨n, n1, n2, n3⟩ := prefixLoop_eq (first.length + 1) first alt rest [] (by omega)
    refine ⟨n, n1, n2, ?_⟩
    unfold finishSub
    simp only [List.headD_cons]
    rw [n3]
    simp only [List.nil_append]
    rw [setLoop_eq]
    unfold restNode
    cases ((first :: alt :: rest).map (·.drop n)).mapM setOf <;> simp

/-! ### `parse` -/

/-- `parse(str, flags, state)`: `_parse_sub` on the whole text, then the checks at the end. -/
def parseSpec (E : Env) (str : Src) (flags : Nat) (state : Option GS) : Except Exc Result × Log :=
  match Tk.new str with
  | .error e => (.error e, [])
  | .ok tk =>
    match subR E (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 ⟨tk, { state.getD GS.init with flags := flags }, []⟩ with
    | .error (e, log) => (.error e, log)
    | .ok (p, s) =>
      (match fixFlags str.isStr s.gs.flags with
        | .error e => .error e
        | .ok fl =>
          if tokAt s.tk.dec s.pos ≠ none then .error (perr tk (lit "unbalanced parenthesis") s.pos)
          else match s.gs.grouprefpos.find? fun r => decide (s.gs.groups ≤ r.1) with
            | some (g, pos) => .error (.pat (lit "invalid group reference " ++ dec g) (some str) (some pos))
            | none => .ok { p, gs := { s.gs with flags := fl },
                            printed := if (flags &&& FLAG_DEBUG) ≠ 0 then dumpSpec 0 p else [] },
        s.log)

theorem checkRefs_eq (str : Src) (n : Nat) : ∀ l : List (Nat × Int), checkRefs str n l =
    match l.find? fun r => decide (n ≤ r.1) with
    | some (g, pos) => .error (.pat (lit "invalid group reference " ++ dec g) (some str) (some pos))
    | none => .ok ()
  | [] => rfl
  | (g, pos) :: r => by
    rw [checkRefs, List.find?]
    by_cases h : n ≤ g
    · rw [if_pos h]; simp [h]
    · rw [if_neg h, checkRefs_eq str n r]; simp [h]

/-- `parse(str, flags=0, state=None)`, `Lib/re/_parser.py:962-987`, for every `str` or bytes pattern, flags,
state and environment: the result or the exception, and the warnings. The pattern is read by `_parse_sub`
from position 0, in verbose mode when the flags say so, in a new state or the one given, whose flags become
`flags`. Then, in this order: `fix_flags` on the flags now in the state; 'unbalanced parenthesis' where
reading stopped, unless that is the end of the text; 'invalid group reference N' at the first conditional
whose group does not exist. The result has the tree and the state, and under `re.DEBUG` the dump is printed.
The model never runs out of fuel, whatever the pattern, unless a callback of the environment says so. -/
def ParseLaw : Prop :=
  (∀ (E : Env) (str : Src) (flags : Nat) (state : Option GS), parse E str flags state = parseSpec E str flags state) ∧
  (∀ (E : Env), (∀ m n, E.warn m n ≠ .error .fuel) → (∀ n, E.lookup n ≠ .error .fuel) →
    ∀ str flags state, (parse E str flags state).1 ≠ .error .fuel)

theorem parse_eq (E : Env) (str : Src) (flags : Nat) (state : Option GS) :
    parse E str flags state = parseSpec E str flags state := by
  unfold parse parseSpec
  cases hn : Tk.new str with
  | error e => rfl
  | ok tk =>
    have h0 := initLaw_proven.2.2.2 str tk hn
    dsimp only
    generalize hs0 : (⟨tk, { state.getD GS.init with flags := flags }, []⟩ : St) = s0
    have hA : At s0.tk 0 := by rw [← hs0]; exact h0
    have htk : s0.tk = tk := by rw [← hs0]
    have conv : ∀ x : Except Exc Result × St, (let (r, s) := x; (r, s.log)) =
        match obsS x with
        | .ok (r, s) => (.ok r, s.log)
        | .error (e, log) => (.error e, log) := by
      intro x; cases x with
      | mk r s => cases r <;> rfl
    refine (conv _).trans ?_
    unfold parseBody
    rw [obsS_bind]
    have hlen : s0.tk.dec.length = str.cps.length := by rw [htk, new_dec hn]
    have hsub := subR_same E hA (F := parseFuel str.cps.length) (by unfold parseFuel; rw [hlen]; omega)
      (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0
    rw [show obsS (parseSub E (parseFuel str.cps.length) (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 s0) =
      subR E (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 s0 from hsub.1]
    cases hq : subR E (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 s0 with
    | error e => rfl
    | ok q =>
      obtain ⟨p, s⟩ := q
      obtain ⟨j, hj⟩ := hsub.2 p s (hsub.1.trans hq)
      have hs := hj.at
      simp only [thenS_ok]
      rw [obsS_bind, obsS_get, thenS_ok, obsS_bind, obsS_lift]
      cases fixFlags str.isStr s.gs.flags with
      | error e => rfl
      | ok fl =>
        simp only [thenS_ok]
        rw [obsS_bind]
        have hm : obsS ((M.modify fun s : St => { s with gs := { s.gs with flags := fl } }) s) =
            .ok ((), s.wg { s.gs with flags := fl }) := rfl
        rw [hm, thenS_ok]
        have hs' : At (s.wg { s.gs with flags := fl }).tk j := hs
        rw [obsS_bind, obsS_snext hs', thenS_ok, obsS_ite, pos_at hs]
        by_cases c1 : tokAt s.tk.dec j = none
        · have c1' : ¬tokAt (s.wg { s.gs with flags := fl }).tk.dec j ≠ none := not_not_intro c1
          rw [if_neg c1', if_neg (not_not_intro c1), obsS_bind, obsS_get, thenS_ok, obsS_bind, obsS_lift, checkRefs_eq]
          have e1 : (s.wg { s.gs with flags := fl }).gs.groups = s.gs.groups := rfl
          have e2 : (s.wg { s.gs with flags := fl }).gs.grouprefpos = s.gs.grouprefpos := rfl
          rw [e1, e2]
          cases s.gs.grouprefpos.find? fun r => decide (s.gs.groups ≤ r.1) with
          | some r => rfl
          | none =>
            simp only [thenS_ok, obsS_pure, dumpOps_eq, List.nil_append]
            rfl
        · have c1' : tokAt (s.wg { s.gs with flags := fl }).tk.dec j ≠ none := c1
          rw [if_pos c1', if_pos c1, obsS_serr hs', Int.sub_zero]
          simp only [fail]
          have : perr (s.wg { s.gs with flags := fl }).tk (lit "unbalanced parenthesis") j =
              perr tk (lit "unbalanced parenthesis") j := by
            show perr s.tk _ _ = _
            rw [hj.2.2, perr_stand, htk]
          rw [this]; rfl

/-! ### No fuel error -/

/-- Not the model's own error. -/
def NF {α : Type} (x : Except Exc α) : Prop := x ≠ .error .fuel
def NoFuel {α : Type} (x : Seen α) : Prop := ∀ log, x ≠ .error (.fuel, log)

/-- An environment whose callbacks do not raise the model's own error. -/
def Env.Clean (E : Env) : Prop := (∀ m n, E.warn m n ≠ .error .fuel) ∧ ∀ n, E.lookup n ≠ .error .fuel

theorem perr_nf (t : Tk) (m : Str) (p : Int) : perr t m p ≠ .fuel := by unfold perr; exact fun h => by cases h
theorem badEnd_nf (t : Tk) : badEnd t ≠ .fuel := by unfold badEnd; exact fun h => by cases h

theorem NF.perr {α : Type} (t : Tk) (m : Str) (p : Int) : NF (.error (perr t m p) : Except Exc α) :=
  fun h => perr_nf t m p (by injection h)
theorem NF.badEnd {α : Type} (t : Tk) : NF (.error (badEnd t) : Except Exc α) :=
  fun h => badEnd_nf t (by injection h)
theorem NF.ok {α : Type} (a : α) : NF (.ok a : Except Exc α) := fun h => by cases h
theorem NoFuel.ok {α : Type} (a : α × St) : NoFuel (.ok a : Seen α) := fun _ h => by cases h
theorem NoFuel.fail {α : Type} (s : St) (m : Str) (p : Int) : NoFuel (fail s m p : Seen α) :=
  fun _ h => perr_nf s.tk m p (by unfold Psr.fail at h; injection h with h; injection h)
theorem NoFuel.failEnd {α : Type} (s : St) : NoFuel (failEnd s : Seen α) :=
  fun _ h => badEnd_nf s.tk (by unfold Psr.failEnd at h; injection h with h; injection h)
theorem NoFuel.error {α : Type} {e : Exc} (l : Log) (h : e ≠ .fuel) : NoFuel (.error (e, l) : Seen α) :=
  fun _ h' => h (by injection h' with h'; injection h')

theorem NoFuel.then {α β : Type} {r : Seen α} {f : α → St → Seen β} (h : NoFuel r)
    (h' : ∀ a s, r = .ok (a, s) → NoFuel (f a s)) : NoFuel (thenS r f) := by
  cases r with
  | error e => intro log hh; exact h log (by cases hh; rfl)
  | ok p => exact h' p.1 p.2 rfl

theorem NF.of_error {α : Type} {x : Except Exc α} {e : Exc} (h : NF x) (hx : x = .error e) : e ≠ .fuel :=
  fun he => h (by rw [hx, he])

/-- Closes the leaves of a specification. -/
macro "leaf" : tactic => `(tactic| first
  | exact NF.perr _ _ _ | exact NF.badEnd _ | exact NF.ok _
  | exact NoFuel.ok _ | exact NoFuel.fail _ _ _ | exact NoFuel.failEnd _
  | (intro h; cases h; done) | (intro _ h; cases h; done))

theorem intDec_nf (l : Nat) (s : Str) : NF (intDec l s) := by unfold intDec; split <;> leaf

theorem untilSpec_nf (term : Nat) (name : Str) (t : Tk) (i : Nat) : NF (untilSpec term name t i) := by
  unfold untilSpec
  dsimp only
  repeat' split
  all_goals leaf

theorem hexSpec_nf (t : Tk) (i c n : Nat) : NF (hexSpec t i c n) := by
  unfold hexSpec
  dsimp only
  repeat' split
  all_goals leaf

theorem nameSpec_nf {E : Env} (hE : E.Clean) (t : Tk) (i : Nat) : NF (nameSpec E t i) := by
  unfold nameSpec
  split
  · leaf
  split
  · leaf
  cases hu : untilSpec 125 (lit "character name") t (i + 1) with
  | error e => exact fun h => (untilSpec_nf _ _ _ _).of_error hu (by injection h)
  | ok p =>
    obtain ⟨name, t'⟩ := p
    dsimp only
    split
    · leaf
    · leaf
    · leaf
    · leaf
    · leaf
    · rename_i e _ _ _ he
      exact fun h => hE.2 name (by rw [he]; injection h with h; rw [h])

theorem classSpec_nf {E : Env} (hE : E.Clean) (t : Tk) (i c : Nat) : NF (classSpec E t i c) := by
  unfold classSpec
  dsimp only
  repeat' split
  all_goals first
    | exact hexSpec_nf _ _ _ _
    | exact nameSpec_nf hE _ _
    | leaf

theorem refSpec_nf (s : GS) (t : Tk) (i j g : Nat) : NF (refSpec s t i j g) := by
  unfold refSpec
  repeat' split
  all_goals leaf

theorem digitSpec_nf (s : GS) (t : Tk) (i c : Nat) : NF (digitSpec s t i c) := by
  unfold digitSpec
  split
  · exact refSpec_nf _ _ _ _ _
  split
  · leaf
  split
  · exact refSpec_nf _ _ _ _ _
  dsimp only
  repeat' split
  all_goals leaf

theorem escapeSpec_nf {E : Env} (hE : E.Clean) (s : GS) (t : Tk) (i c : Nat) : NF (escapeSpec E s t i c) := by
  unfold escapeSpec
  dsimp only
  repeat' split
  all_goals first
    | exact hexSpec_nf _ _ _ _
    | exact nameSpec_nf hE _ _
    | exact digitSpec_nf _ _ _ _
    | leaf

theorem onSpec_nf (t : Tk) : ∀ (rest : Str) (add c i : Nat), NF (onSpec t add c rest i) := by
  intro rest
  induction rest with
  | nil =>
    intro add c i; unfold onSpec; dsimp only
    repeat' split
    all_goals leaf
  | cons x r ih =>
    intro add c i; unfold onSpec; dsimp only
    repeat' split
    all_goals first
      | exact ih _ _ _
      | leaf

theorem offSpec_nf (t : Tk) : ∀ (rest : Str) (del c i : Nat), NF (offSpec t del c rest i) := by
  intro rest
  induction rest with
  | nil =>
    intro add c i; unfold offSpec; dsimp only
    repeat' split
    all_goals leaf
  | cons x r ih =>
    intro add c i; unfold offSpec; dsimp only
    repeat' split
    all_goals first
      | exact ih _ _ _
      | leaf

theorem offSpecTop_nf (t : Tk) (add i : Nat) : NF (offSpecTop t add i) := by
  have key : ∀ first : Except Exc (Nat × Nat), NF first → NF (match first with
      | .error e => .error e
      | .ok (del, j) =>
        if add &&& del ≠ 0 then .error (perr t (lit "bad inline flags: flag turned on and off") ((j : Int) - 1))
        else .ok (.inner add del j) : Except Exc FlagR) := by
    intro first h
    cases first with
    | error e => exact fun h' => h.of_error rfl (by injection h')
    | ok p => dsimp only; split <;> leaf
  unfold offSpecTop
  refine key _ ?_
  repeat' split
  all_goals first
    | exact offSpec_nf _ _ _ _ _
    | leaf

theorem flagsSpec_nf (t : Tk) (i c : Nat) : NF (flagsSpec t i c) := by
  have hoff : flagsSpec t i c = if c = 45 then offSpecTop t 0 i
      else match onSpec t 0 c (t.dec.drop i) i with
        | .error e => .error e
        | .ok (add, x, j) =>
          if x = 41 then .ok (.glob add j) else if x = 45 then offSpecTop t add j else .ok (.inner add 0 j) := rfl
  rw [hoff]
  split
  · exact offSpecTop_nf _ _ _
  · cases hq : onSpec t 0 c (t.dec.drop i) i with
    | error e => exact fun h => (onSpec_nf t _ _ _ _).of_error hq (by injection h)
    | ok p =>
      dsimp only
      repeat' split
      all_goals first
        | exact offSpecTop_nf _ _ _
        | leaf

theorem nameS_nf (s : St) (n : Str) (p : Int) : NoFuel (nameS s n p) := by
  unfold nameS nameCheck
  cases h1 : !(s.tk.istext || n.all (· < 128)) with
  | true => simp only [if_true]; exact NoFuel.fail s _ _
  | false =>
    cases h2 : !UnicodeObj.pyUnicodeIsIdentifier n with
    | true => simp only [if_true, Bool.false_eq_true, if_false]; exact NoFuel.fail s _ _
    | false => simp only [Bool.false_eq_true, if_false]; leaf

theorem untilS_nf (term : Nat) (s : St) (i : Nat) : NoFuel (untilS term s i) := by
  unfold untilS
  split
  · rename_i e he; exact NoFuel.error _ ((untilSpec_nf _ _ _ _).of_error he)
  · leaf

theorem lookS_nf (s : St) (g i : Nat) : NoFuel (lookS s g i) := by
  unfold lookS
  repeat' split
  all_goals leaf

theorem headPSpec_nf (s : St) (i : Nat) : NoFuel (headPSpec s i) := by
  unfold headPSpec
  split
  · split
    · leaf
    exact (untilS_nf _ _ _).then fun _ _ _ => (nameS_nf _ _ _).then fun _ _ _ => NoFuel.ok _
  split
  · split
    · leaf
    refine (untilS_nf _ _ _).then fun _ _ _ => (nameS_nf _ _ _).then fun _ _ _ => ?_
    split
    · leaf
    split
    · leaf
    exact (lookS_nf _ _ _).then fun _ _ _ => NoFuel.ok _
  repeat' split
  all_goals leaf

theorem lookSpec_nf (x : Str) (s : St) (i : Nat) : NoFuel (lookSpec x s i) := by
  unfold lookSpec
  repeat' split
  all_goals leaf

theorem condSpec_nf (E : Env) (s : St) (i : Nat) : NoFuel (condSpec E s i) := by
  unfold condSpec
  refine (untilS_nf _ _ _).then fun name s1 _ => NoFuel.then ?_ fun _ _ _ =>
    (lookS_nf _ _ _).then fun _ _ _ => NoFuel.ok _
  split
  · split
    · rename_i e he; exact NoFuel.error _ ((intDec_nf _ _).of_error he)
    · repeat' split
      all_goals leaf
  · refine (nameS_nf _ _ _).then fun _ _ _ => ?_
    split <;> leaf

theorem skipTo_nf (c : Nat) (s : St) (i : Nat) : NoFuel (skipTo c s i) := by
  unfold skipTo
  dsimp only
  repeat' split
  all_goals leaf

theorem headSpec_nf (E : Env) (b : Bool) (start : Int) (s : St) (i : Nat) : NoFuel (headSpec E b start s i) := by
  unfold headSpec
  by_cases c1 : tokAt s.tk.dec i ≠ some [63]
  · rw [if_pos c1]; leaf
  rw [if_neg c1]
  by_cases l1 : lone s.tk.dec (i + 1)
  · rw [if_pos l1]; leaf
  rw [if_neg l1]
  cases tokAt s.tk.dec (i + 1) with
  | none => exact NoFuel.fail _ _ _
  | some x =>
  dsimp only
  by_cases l2 : lone s.tk.dec (i + 1 + x.length)
  · rw [if_pos l2]; leaf
  rw [if_neg l2]
  by_cases d1 : x = [80]
  · rw [if_pos d1]; exact headPSpec_nf _ _
  rw [if_neg d1]
  by_cases d2 : x = [58]
  · rw [if_pos d2]; leaf
  rw [if_neg d2]
  by_cases d3 : x = [35]
  · rw [if_pos d3]
    refine (skipTo_nf _ _ _).then fun r s' _ => ?_
    split <;> leaf
  rw [if_neg d3]
  by_cases d4 : x = [61] ∨ x = [33] ∨ x = [60]
  · rw [if_pos d4]; exact lookSpec_nf _ _ _
  rw [if_neg d4]
  by_cases d5 : x = [40]
  · rw [if_pos d5]; exact condSpec_nf _ _ _
  rw [if_neg d5]
  by_cases d6 : x = [62]
  · rw [if_pos d6]; leaf
  rw [if_neg d6]
  by_cases d7 : (flagOf x).isSome ∨ x = [45]
  · rw [if_pos d7]
    cases hf : flagsSpec s.tk (i + 1 + x.length) (x.headD 0) with
    | error e => exact NoFuel.error _ ((flagsSpec_nf _ _ _).of_error hf)
    | ok r =>
      cases r with
      | inner => exact NoFuel.ok _
      | glob => dsimp only; split <;> leaf
  · rw [if_neg d7]; leaf

theorem warnIf_nf {E : Env} (hE : E.Clean) (c : Prop) [Decidable c] (m : Str) (n : Nat) (s : St) :
    NoFuel (warnIf c E m n s) := by
  unfold warnIf warned
  split
  · split
    · leaf
    · rename_i e he; exact NoFuel.error _ fun h => hE.1 _ _ (by rw [he, h])
  · leaf

theorem memberSpec_nf {E : Env} (hE : E.Clean) (t : Tk) (x : Str) (i : Nat) : NF (memberSpec E t x i) := by
  unfold memberSpec
  split
  · exact classSpec_nf hE _ _ _
  · leaf

theorem rangeSpec_nf {E : Env} (hE : E.Clean) (here : Int) (n : Nat) (x : Str) (lo : Node) (s : St) (k : Nat) :
    NoFuel (rangeSpec E here n x lo s k) := by
  unfold rangeSpec
  cases tokAt s.tk.dec k with
  | none => leaf
  | some y =>
    dsimp only
    split
    · leaf
    split
    · leaf
    refine (warnIf_nf hE _ _ _ _).then fun _ s1 _ => ?_
    split
    · rename_i e he; exact NoFuel.error _ ((memberSpec_nf hE _ _ _).of_error he)
    · repeat' split
      all_goals leaf

theorem setStep_nf {E : Env} (hE : E.Clean) (here : Int) (n : Nat) (b : Bool) (s : St) (i : Nat) :
    NoFuel (setStep E here n b s i) := by
  unfold setStep
  cases tokAt s.tk.dec i with
  | none => leaf
  | some x =>
    dsimp only
    split
    · leaf
    split
    · leaf
    refine (warnIf_nf hE _ _ _ _).then fun _ s1 _ => ?_
    split
    · rename_i e he; exact NoFuel.error _ ((memberSpec_nf hE _ _ _).of_error he)
    · split
      · split
        · leaf
        · exact rangeSpec_nf hE _ _ _ _ _ _
      · leaf

theorem setRun_nf {E : Env} (hE : E.Clean) (here : Int) (n : Nat) : ∀ (k : Nat) (set : List SetItem) (s : St) (i : Nat),
    s.tk.dec.length - i ≤ k → NoFuel (setRun E here n set s i) := by
  intro k
  induction k with
  | zero =>
    intro set s i hk
    rw [setRun]
    cases hq : setStep E here n (decide (set ≠ [])) s i with
    | error e => intro log h; exact setStep_nf hE _ _ _ _ _ log (by rw [hq]; injection h with h; rw [h])
    | ok p =>
      obtain ⟨⟨r, j⟩, s'⟩ := p
      have := (setStep_ok hq).2
      omega
  | succ k ih =>
    intro set s i hk
    rw [setRun]
    cases hq : setStep E here n (decide (set ≠ [])) s i with
    | error e => intro log h; exact setStep_nf hE _ _ _ _ _ log (by rw [hq]; injection h with h; rw [h])
    | ok p =>
      obtain ⟨⟨r, j⟩, s'⟩ := p
      obtain ⟨⟨hij, hl, l, rfl⟩, hin⟩ := setStep_ok hq
      cases r with
      | stop last => leaf
      | more item =>
        dsimp only
        rw [dif_pos ⟨by omega, hin, rfl⟩]
        exact ih _ _ _ (by show s.tk.dec.length - j ≤ k; omega)

theorem charSetSpec_nf {E : Env} (hE : E.Clean) (n : Nat) (s : St) (i : Nat) : NoFuel (charSetSpec E n s i) := by
  unfold charSetSpec
  refine (warnIf_nf hE _ _ _ _).then fun _ s1 _ => ?_
  dsimp only
  generalize (if decide (tokAt s1.tk.dec i = some [94]) = true then i + 1 else i) = k
  split
  · leaf
  · exact (setRun_nf hE _ _ _ _ _ _ (Nat.le_refl _)).then fun _ _ _ => NoFuel.ok _

theorem boundSpec_nf (E : Env) (x : Str) : NF (boundSpec E x) := by
  unfold boundSpec
  split
  · rename_i e he; exact fun h => (intDec_nf _ _).of_error he (by injection h)
  · split <;> leaf

theorem boundsSpec_nf (E : Env) (t : Tk) (x : Str) (i : Nat) : NF (boundsSpec E t x i) := by
  unfold boundsSpec
  split
  · leaf
  split
  · leaf
  split
  · leaf
  split
  · leaf
  dsimp only
  generalize (if decide (tokAt t.dec (i + (digitsAt t.dec i).length) = some [44]) = true then
    digitsAt t.dec (i + (digitsAt t.dec i).length + 1) else digitsAt t.dec i) = hi
  generalize (if decide (tokAt t.dec (i + (digitsAt t.dec i).length) = some [44]) = true then
    i + (digitsAt t.dec i).length + 1 + hi.length else i + (digitsAt t.dec i).length) = b
  split
  · leaf
  split
  · leaf
  split
  · leaf
  split
  · rename_i e he
    split at he
    · cases he
    · exact fun h => (boundSpec_nf _ _).of_error he (by injection h)
  · split
    · leaf
    split
    · rename_i e he; exact fun h => (boundSpec_nf _ _).of_error he (by injection h)
    · split <;> leaf

theorem quantSpec_nf (E : Env) (sub : List Node) (x : Str) (s : St) (i : Nat) : NoFuel (quantSpec E sub x s i) := by
  unfold quantSpec
  split
  · rename_i e he; exact NoFuel.error _ ((boundsSpec_nf _ _ _ _).of_error he)
  · leaf
  · split
    · leaf
    · leaf
    · leaf
    · dsimp only
      repeat' split
      all_goals leaf

theorem closeS_nf (start : Int) (s : St) : NoFuel (closeS start s) := by
  unfold closeS
  repeat' split
  all_goals leaf

theorem openS_nf (name : Option Str) (s : St) : NoFuel (openS name s) := by
  have h : ∀ gs, opengroup name s.gs ≠ (.error .fuel, gs) := by
    intro gs
    obtain ⟨o1, o2, _⟩ := opengroupLaw_proven s.gs name
    by_cases h : s.gs.groupwidths.length + 1 > MAXGROUPS
    · rw [o1 h]; intro h; cases h
    · obtain ⟨o3, o4⟩ := o2 (Nat.le_of_not_lt h)
      cases name with
      | none => rw [o3]; intro h; cases h
      | some n =>
        cases hz : s.gs.groupdict.lookup n with
        | some og => rw [(o4 n).1 og hz]; intro h; cases h
        | none => rw [((o4 n).2 hz).1]; intro h; cases h
  unfold openS
  split
  · leaf
  · split <;> leaf
  · rename_i e gs _ he
    exact NoFuel.error _ fun hf => h gs (by rw [he, hf])

theorem groupWidth_nf (gw : List (Option (Nat × Nat))) (g : Nat) : NF (groupWidth gw g) := by
  unfold groupWidth
  repeat' split
  all_goals leaf

mutual
  theorem subWidth_nf (gw : List (Option (Nat × Nat))) : ∀ p : WSub, NF (subWidth gw p)
    | .mk (some w) d => by rw [subWidth]; leaf
    | .mk none data => by
      rw [subWidth]
      cases hq : loopWidth gw data 0 0 with
      | ok p => exact NF.ok _
      | error e => exact fun h => (loopWidth_nf gw data 0 0).of_error hq (by injection h)
  theorem loopWidth_nf (gw : List (Option (Nat × Nat))) : ∀ (l : List WItem) (lo hi : Nat), NF (loopWidth gw l lo hi)
    | [], lo, hi => by rw [loopWidth]; leaf
    | .branch alts :: r, lo, hi => by
      rw [loopWidth]
      cases hq : altsWidth gw alts MAXWIDTH 0 with
      | ok p => exact loopWidth_nf gw r _ _
      | error e => exact fun h => (altsWidth_nf gw alts _ _).of_error hq (by injection h)
    | .atomic p :: r, lo, hi => by
      rw [loopWidth]
      cases hq : subWidth gw p with
      | ok p => exact loopWidth_nf gw r _ _
      | error e => exact fun h => (subWidth_nf gw p).of_error hq (by injection h)
    | .subpattern p :: r, lo, hi => by
      rw [loopWidth]
      cases hq : subWidth gw p with
      | ok p => exact loopWidth_nf gw r _ _
      | error e => exact fun h => (subWidth_nf gw p).of_error hq (by injection h)
    | .repeat_ mn mx p :: r, lo, hi => by
      rw [loopWidth]
      cases hq : subWidth gw p with
      | ok p => exact loopWidth_nf gw r _ _
      | error e => exact fun h => (subWidth_nf gw p).of_error hq (by injection h)
    | .unit :: r, lo, hi => by rw [loopWidth]; exact loopWidth_nf gw r _ _
    | .groupref g :: r, lo, hi => by
      rw [loopWidth]
      cases hq : groupWidth gw g with
      | ok p => exact loopWidth_nf gw r _ _
      | error e => exact fun h => (groupWidth_nf gw g).of_error hq (by injection h)
    | .gex yes (some no) :: r, lo, hi => by
      rw [loopWidth]
      cases hq : subWidth gw yes with
      | error e => exact fun h => (subWidth_nf gw yes).of_error hq (by injection h)
      | ok p =>
        dsimp only
        cases hq' : subWidth gw no with
        | ok p => exact loopWidth_nf gw r _ _
        | error e => exact fun h => (subWidth_nf gw no).of_error hq' (by injection h)
    | .gex yes none :: r, lo, hi => by
      rw [loopWidth]
      cases hq : subWidth gw yes with
      | error e => exact fun h => (subWidth_nf gw yes).of_error hq (by injection h)
      | ok p => exact loopWidth_nf gw r _ _
    | .success :: r, lo, hi => by rw [loopWidth]; leaf
    | .other :: r, lo, hi => by rw [loopWidth]; exact loopWidth_nf gw r _ _
  theorem altsWidth_nf (gw : List (Option (Nat × Nat))) : ∀ (l : List WSub) (i j : Nat), NF (altsWidth gw l i j)
    | [], i, j => by rw [altsWidth]; leaf
    | p :: r, i, j => by
      rw [altsWidth]
      cases hq : subWidth gw p with
      | ok p => exact altsWidth_nf gw r _ _
      | error e => exact fun h => (subWidth_nf gw p).of_error hq (by injection h)
end

theorem closeGroupS_nf (group : Option Nat) (p : List Node) (s : St) : NoFuel (closeGroupS group p s) := by
  cases group with
  | none => exact NoFuel.ok _
  | some g =>
    have h : ∀ gs, closegroup g p s.gs ≠ (.error .fuel, gs) := by
      intro gs h
      unfold closegroup treeWidth at h
      simp only [M.bind_app, M.get_app, M.modify_app, M.lift] at h
      have hw := subWidth_nf s.gs.groupwidths (.mk none (ofNodes p))
      cases hq : subWidth s.gs.groupwidths (.mk none (ofNodes p)) with
      | error e =>
        rw [hq] at h
        simp only [Prod.mk.injEq, Except.error.injEq] at h
        exact hw.of_error hq h.1
      | ok w =>
        rw [hq] at h
        dsimp only at h
        split at h <;> cases h
    unfold closeGroupS
    dsimp only
    split
    · leaf
    · rename_i e gs he
      exact NoFuel.error _ fun hf => h gs (by rw [he, hf])

theorem seqStep_nf {E : Env} (hE : E.Clean) {P : SeqF} {G : BodyF} {s : St} {i : Nat} (h : At s.tk i)
    (hP : i < s.tk.dec.length → ∀ v n f sub t j, At t.tk j → i < j → t.tk.dec = s.tk.dec → NoFuel (P v n f sub t))
    (hG : i < s.tk.dec.length → ∀ v n st hd t j, At t.tk j → i < j → t.tk.dec = s.tk.dec →
      NoFuel (G v n st hd t) ∧ ∀ r t', G v n st hd t = .ok (r, t') → ∃ k, Adv t t' j k)
    (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) :
    NoFuel (seqStep E P G verbose nested first sub s i) := by
  unfold seqStep
  cases hx : tokAt s.tk.dec i with
  | none => exact NoFuel.ok _
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he] at hlt
    have hP := hP hin
    have hG := hG hin
    dsimp only
    by_cases c0 : x = [124] ∨ x = [41]
    · rw [if_pos c0]; leaf
    rw [if_neg c0]
    by_cases l1 : lone s.tk.dec (i + x.length)
    · rw [if_pos l1]; leaf
    rw [if_neg l1]
    have h1 := at_mv s l1
    have a1 : Adv s (s.mv (i + x.length)) i (i + x.length) := ⟨by omega, l1, rfl⟩
    have go : ∀ {v sub t j}, Adv (s.mv (i + x.length)) t (i + x.length) j → NoFuel (P v nested first sub t) := by
      intro v sub t j ht
      have a := a1.trans ht
      exact hP _ _ _ _ _ j a.at (by have := ht.1; omega) a.dec
    have go0 : ∀ {v sub}, NoFuel (P v nested first sub (s.mv (i + x.length))) := fun {v sub} => go (Adv.refl h1)
    split
    · exact go0
    split
    · refine (skipTo_nf _ _ _).then fun r t hk => ?_
      obtain ⟨b, j⟩ := r
      obtain ⟨k1, k2, rfl⟩ := skipTo_ok hk
      exact go (j := j) ⟨k1, k2, rfl⟩
    split
    · cases hq : escapeSpec E s.gs s.tk (i + x.length) (x.getD 1 0) with
      | error e => exact NoFuel.error _ ((escapeSpec_nf hE _ _ _ _).of_error hq)
      | ok p =>
        obtain ⟨code, k⟩ := p
        obtain ⟨k1, k2⟩ := escapeSpec_ok l1 hq
        exact go (j := k) ⟨k1, k2, rfl⟩
    split
    · exact go0
    split
    · refine (charSetSpec_nf hE _ _ _).then fun r t hq => ?_
      obtain ⟨r, j⟩ := r
      exact go (charSetSpec_ok h1 hq)
    split
    · refine (quantSpec_nf _ _ _ _ _).then fun r t hq => ?_
      obtain ⟨r, j⟩ := r
      exact go (quantSpec_ok h1 hq)
    split
    · exact go0
    split
    · refine (headSpec_nf _ _ _ _ _).then fun r t hq => ?_
      obtain ⟨hd, j⟩ := r
      have ht := headSpec_ok h1 hq
      have a := a1.trans ht
      have hij : i < j := by have := ht.1; omega
      have hb : ∀ hd, NoFuel (thenS (G verbose nested i hd t) fun items s => P verbose nested first (sub ++ items) s) := by
        intro hd
        have hg := hG verbose nested i hd t j a.at hij a.dec
        refine hg.1.then fun r t' e => ?_
        obtain ⟨k, hk⟩ := hg.2 r t' e
        exact hP _ _ _ _ _ k hk.at (by have := hk.1; omega) (by rw [hk.dec, a.dec])
      cases hd <;> first
        | exact hb _
        | exact go ht
    split <;> exact go0

theorem bodyStep_nf {P : SeqF} {S : SubF} {s : St} {i : Nat} (h : At s.tk i)
    (hP : ∀ v n f sub t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec → NoFuel (P v n f sub t))
    (hP' : ∀ v n f sub r t', P v n f sub s = .ok (r, t') → ∃ k, Adv s t' i k)
    (hS : ∀ v n t, At t.tk i → t.tk.dec = s.tk.dec → NoFuel (S v n t))
    (verbose : Bool) (nested : Nat) (start : Int) (head : Head) :
    NoFuel (bodyStep P S verbose nested start head s) := by
  unfold bodyStep
  cases head with
  | item n => exact NoFuel.ok _
  | nothing => exact NoFuel.ok _
  | flags => exact NoFuel.ok _
  | look negated dir reset =>
    exact (hS _ _ _ h rfl).then fun _ _ _ => (closeS_nf _ _).then fun _ _ _ => NoFuel.ok _
  | cond g =>
    dsimp only
    refine (hP _ _ _ _ _ i h (Nat.le_refl _) rfl).then fun yes t e => ?_
    obtain ⟨j, hj⟩ := hP' _ _ _ _ _ _ e
    split
    · split
      · leaf
      rename_i l1
      rw [pos_at hj.at] at l1 ⊢
      refine (hP _ _ _ _ _ (j + 1) (at_mv t l1) (by have := hj.1; omega) hj.dec).then fun _ _ _ => ?_
      split
      · leaf
      · exact (closeS_nf _ _).then fun _ _ _ => NoFuel.ok _
    · exact (closeS_nf _ _).then fun _ _ _ => NoFuel.ok _
  | group capture atomic name add del =>
    dsimp only
    have h0 : NoFuel (if capture then thenS (openS name s) fun g s => .ok (some g, s) else .ok (none, s) :
        Seen (Option Nat)) := by
      split
      · exact (openS_nf _ _).then fun _ _ _ => NoFuel.ok _
      · leaf
    refine h0.then fun group t hq => ?_
    have ht : t.tk = s.tk := by
      cases capture with
      | false => simp only [Bool.false_eq_true, if_false] at hq; cases hq; rfl
      | true =>
        simp only [if_true] at hq
        cases ho : openS name s with
        | error e => rw [ho] at hq; cases hq
        | ok p => obtain ⟨g, s'⟩ := p; rw [ho] at hq; cases hq; exact opened_tk ho
    exact (hS _ _ _ (by rw [ht]; exact h) (by rw [ht])).then fun _ _ _ => (closeS_nf _ _).then fun _ _ _ =>
      (closeGroupS_nf _ _ _).then fun _ _ _ => NoFuel.ok _

/-- With the fuel of `enough` the model's own error does not appear. -/
theorem never (E : Env) (hE : E.Clean) : ∀ F : Nat,
    (∀ v n f sub s i, At s.tk i → 4 * (s.tk.dec.length - i) + 1 ≤ F → NoFuel (seqN E F v n f sub s)) ∧
    (∀ v n items s i, At s.tk i → 4 * (s.tk.dec.length - i) + 2 ≤ F → NoFuel (altN E F v n items s)) ∧
    (∀ v n s i, At s.tk i → 4 * (s.tk.dec.length - i) + 3 ≤ F → NoFuel (subN E F v n s)) ∧
    (∀ v n st hd s i, At s.tk i → 4 * (s.tk.dec.length - i) + 4 ≤ F → NoFuel (bodyN E F v n st hd s)) := by
  intro F
  induction F with
  | zero => exact ⟨fun _ _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ h => by omega,
      fun _ _ _ _ _ _ _ h => by omega⟩
  | succ F ih =>
    obtain ⟨iP, iA, iS, iG⟩ := ih
    obtain ⟨eP, _, eS, eG⟩ := enough E F
    refine ⟨fun v n f sub s i h hF => ?_, fun v n items s i h hF => ?_, fun v n s i h hF => ?_,
      fun v n st hd s i h hF => ?_⟩
    · rw [seq_step E F v n f sub h]
      exact seqStep_nf hE h
        (fun hin v n f sub t j ht hj hd => iP _ _ _ _ _ j ht (by rw [hd]; omega))
        (fun hin v n st hd' t j ht hj hd => ⟨iG _ _ _ _ _ j ht (by rw [hd]; omega),
          (eG _ _ _ _ _ j ht (by rw [hd]; omega)).2⟩) v n f sub
    · have hP' : ∀ v n f sub r s', seqN E F v n f sub s = .ok (r, s') → ∃ j, Adv s s' i j :=
        fun v n f sub => (eP _ _ _ _ _ i h (by omega)).2
      rw [alt_step E F v n items (hP' _ _ _ _)]
      unfold altStep
      refine (iP _ _ _ _ _ i h (by omega)).then fun item t e => ?_
      obtain ⟨j, hj⟩ := hP' _ _ _ _ _ _ e
      rw [pos_at hj.at]
      by_cases c1 : tokAt t.tk.dec j = some [124]
      · rw [if_pos c1]
        by_cases l1 : lone t.tk.dec (j + 1)
        · rw [if_pos l1]; leaf
        · rw [if_neg l1]
          have hin := (tokEnd_lt c1).2.2
          have hd := hj.dec
          have := hj.1
          exact iA _ _ _ _ (j + 1) (at_mv t l1) (by show 4 * (t.tk.dec.length - (j + 1)) + 2 ≤ F; rw [hd] at hin ⊢; omega)
      · rw [if_neg c1]; leaf
    · rw [sub_step]
      exact (iA _ _ _ _ i h (by omega)).then fun _ _ _ => NoFuel.ok _
    · rw [body_step E F v n st hd h
        (fun v n f sub t k ht hk hd => (eP v n f sub t k ht (by rw [hd]; omega)).2)
        (fun v n t k ht hk hd => (eS v n t k ht (by rw [hd]; omega)).2)]
      exact bodyStep_nf h
        (fun v n f sub t j ht hj hd => iP _ _ _ _ _ j ht (by rw [hd]; omega))
        (fun v n f sub => (eP v n f sub s i h (by omega)).2)
        (fun v n t ht hd => iS _ _ _ i ht (by rw [hd]; omega)) v n st hd

theorem fixFlags_nf (b : Bool) (n : Nat) : NF (fixFlags b n) := by
  unfold fixFlags
  repeat' split
  all_goals leaf

theorem new_nf (str : Src) : NF (Tk.new str) := by
  cases str with
  | str s => rw [initLaw_proven.1]; split <;> leaf
  | bytes s => rw [initLaw_proven.2.1]; split <;> leaf
  | other ty => rw [initLaw_proven.2.2.1]; leaf

theorem parseLaw_proven : ParseLaw := by
  refine ⟨parse_eq, fun E hw hl str flags state => ?_⟩
  rw [parse_eq]
  unfold parseSpec
  cases hn : Tk.new str with
  | error e => exact fun h => (new_nf str).of_error hn (by injection h)
  | ok tk =>
    have h0 := initLaw_proven.2.2.2 str tk hn
    dsimp only
    have hA : At (⟨tk, { state.getD GS.init with flags := flags }, []⟩ : St).tk 0 := h0
    have hs := subR_same E hA (Nat.le_refl _) (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0
    have hf := (never E ⟨hw, hl⟩ _).2.2.1 (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 _ 0 hA (Nat.le_refl _)
    rw [hs.1] at hf
    cases hq : subR E (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0 ⟨tk, { state.getD GS.init with flags := flags }, []⟩ with
    | error e =>
      obtain ⟨e, log⟩ := e
      dsimp only
      exact fun h => hf log (by rw [hq]; injection h with h; rw [h])
    | ok q =>
      obtain ⟨p, s⟩ := q
      dsimp only
      cases hx : fixFlags str.isStr s.gs.flags with
      | error e => exact fun h => (fixFlags_nf _ _).of_error hx (by injection h)
      | ok fl =>
        dsimp only
        split
        · exact NF.perr _ _ _
        · split <;> (intro h; cases h)

end PyLean.TextLibs.Re.Psr
