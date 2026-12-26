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
from a bound linear in the text on, and the last that non-capturing groups without flags are replaced by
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
  (∀ sub, unpackGroups sub = sub.flatMap fun n => match n with
    | .subpattern none 0 0 p => p
    | n => [n])

theorem parseSeqLaw_proven : ParseSeqLaw := by
  refine ⟨fun E v n f sub s i h => ?_, fun E v n f sub r s s' i h e => ?_, fun E v n f sub s i F h hF => ?_,
    fun sub => ?_⟩
  · rw [← (seqR_same E h (Nat.le_succ_of_le (Nat.le_refl _)) v n f sub).1, seq_step E _ v n f sub h]
    exact (seqStep_same E h
      (fun hin v n f sub t j ht hj hd => seqR_same E ht (by rw [hd]; omega) v n f sub)
      (fun hin v n st hd' t j ht hj hd => bodyR_same E ht (by rw [hd]; omega) v n st hd') v n f sub).1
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
negated, else as a `BRANCH`. The model's fuel does not matter from a bound linear in the text on. -/
def ParseSubLaw : Prop :=
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i : Nat), At s.tk i →
    subR E verbose nested s = thenS (altR E verbose nested [] s) fun items s => .ok (finishSub items, s)) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (items : List (List Node)) (s : St) (i : Nat), At s.tk i →
    altR E verbose nested items s = altStep (seqR E) (altR E) verbose nested items s) ∧
  (∀ one, finishSub [one] = one) ∧
  (∀ first alt rest, ∃ n, Agree first (alt :: rest) n ∧ ¬Agree first (alt :: rest) (n + 1) ∧
    finishSub (first :: alt :: rest) = first.take n ++ [restNode ((first :: alt :: rest).map (·.drop n))]) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i fuel : Nat), At s.tk i →
    4 * (s.tk.dec.length - i) + 3 ≤ fuel → obsS (parseSub E fuel verbose nested s) = subR E verbose nested s)

theorem parseSubLaw_proven : ParseSubLaw := by
  refine ⟨fun E v n s i h => ?_, fun E v n items s i h => ?_, fun _ => rfl, fun first alt rest => ?_,
    fun E v n s i F h hF => (subR_same E h hF v n).1⟩
  · rw [← (subR_same E h (Nat.le_refl _) v n).1, sub_step, (altR_same E h (Nat.le_refl _) v n []).1]
  · rw [← (altR_same E h (Nat.le_refl _) v n items).1]
    have hP : ∀ v n f sub, Same s i (seqN E (4 * (s.tk.dec.length - i) + 1) v n f sub s) (seqR E v n f sub s) :=
      fun v n f sub => seqR_same E h (Nat.le_refl _) v n f sub
    rw [alt_step E _ v n items fun r s' e => (hP _ _ _ _).2 r s' e]
    exact (altStep_same h hP
      (fun hin v n items t j ht hj hd => altR_same E ht (by rw [hd]; omega) v n items) v n items).1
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
def NoFuel {α : Type} (x : Seen α) : Prop := ∀ log, x ≠ .error (.fuel, log)

end PyLean.TextLibs.Re.Psr
