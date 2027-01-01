import PyLean.CoreLibs.Cmk.Laws
import PyLean.CoreLibs.Cin.Proofs
import PyLean.CoreLibs.Cln.Proofs

/-! Cmk: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cmk
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

section
variable {O S : Type} [DecidableEq O] {W : World O S}
theorem word_iff (v : O) : Cin.should_ (W.text v) ≠ 0 ↔ Word W v := by
  have h := Cin.law.should (W.text v)
  constructor
  · intro a; apply Classical.byContradiction; intro b; exact a (h.2 b)
  · intro a b; have := h.1 a; change Cin.should_ _ = 1 at this; rw [this] at b; exact absurd b (by decide)
theorem getD_at {s : St O S} {t : O} {i : Nat} {v : O} : (s.tup t).getD i none = some v ↔ At s t i v := by
  unfold At; rw [List.getD_eq_getElem?_getD]
  cases (s.tup t)[i]? with
  | none => simp
  | some x => simp
theorem put_fun {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : Cln.put f a b = fun o => if o = a then b else f o := rfl
theorem map_noted (m : Option Bool) : (m.map fun _ => true) = noted m := by cases m <;> rfl
theorem loop_ok (rec_ : O → Option Bool → St O S → Res O S) (t : O) : ∀ i m s, Interned W rec_ t i m s (loop_ W rec_ t i m s)
  | 0, m, s => .done
  | i + 1, m, s => by
    unfold loop_
    cases a : (s.tup t).getD i none with
    | none => exact .null fun v h => by rw [getD_at.2 h] at a; cases a
    | some v =>
      have a := getD_at.1 a
      dsimp only
      cases k : W.sort v with
      | str =>
        dsimp only
        by_cases w : Cin.should_ (W.text v) ≠ 0
        · rw [if_pos w]
          have w := (word_iff v).1 w
          generalize e : W.intern v s.out = r
          obtain ⟨y, x⟩ := r
          by_cases d : v = y
          · subst d; rw [if_neg (by simp)]; exact .same a k w e (loop_ok rec_ t i _ _)
          · rw [if_pos d, map_noted]; exact .new a k w e (fun h => d h.symm) (loop_ok rec_ t i _ _)
        · rw [if_neg w]; exact .keep a (.inr ⟨k, fun h => w ((word_iff v).2 h)⟩) (loop_ok rec_ t i _ _)
      | other => exact .keep a (.inl k) (loop_ok rec_ t i _ _)
      | tuple =>
        dsimp only
        cases e : rec_ v none s with
        | none => exact .tupleDeep a k e
        | some r => obtain ⟨r, m', s'⟩ := r; cases r with
          | error e' => exact .tupleFails a k e
          | ok u => exact .tuple a k e (loop_ok rec_ t i _ _)
      | frozen =>
        dsimp only
        generalize e : W.toTuple v s.out = q
        obtain ⟨q, x⟩ := q
        cases q with
        | error e' => exact .listFails a k e
        | ok q =>
          obtain ⟨tmp, l⟩ := q
          dsimp only
          rw [put_fun]
          cases f : rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } with
          | none => exact .setDeep a k e f
          | some r => obtain ⟨r, m', s'⟩ := r; cases r with
            | error e' => exact .setFails a k e f
            | ok u =>
              dsimp only
              by_cases h : m' = some true
              · rw [if_pos h]; subst h
                generalize g : W.newSet tmp (s'.tup tmp) s'.out = z
                obtain ⟨z, y⟩ := z
                cases z with
                | error e' => exact .setNewFails a k e f g
                | ok w => dsimp only; rw [map_noted]; exact .setNew a k e f g (loop_ok rec_ t i _ _)
              · rw [if_neg h]; exact .setSame a k e f h (loop_ok rec_ t i _ _)
theorem at_one {s : St O S} {t : O} {i : Nat} {v w : O} (a : At s t i v) (b : At s t i w) : v = w := by unfold At at a b; rw [a] at b; cases b; rfl
/-- The rules leave one result. -/
theorem interned_one {rec_ : O → Option Bool → St O S → Res O S} {t : O} {i : Nat} {m : Option Bool} {s : St O S} {r : Res O S} (h : Interned W rec_ t i m s r) : r = loop_ W rec_ t i m s := by
  induction h with
  | done => rfl
  | null a =>
    unfold loop_
    rename_i i m s
    cases b : (s.tup t).getD i none with
    | none => rfl
    | some v => exact absurd (getD_at.1 b) (a v)
  | keep a k _ ih =>
    unfold loop_; rw [getD_at.2 a]; rcases k with k | ⟨k, w⟩
    · simp only [k]; exact ih
    · simp only [k]; rw [if_neg fun h => w ((word_iff _).1 h)]; exact ih
  | same a k w e _ ih => unfold loop_; rw [getD_at.2 a]; simp only [k]; rw [if_pos ((word_iff _).2 w), e, if_neg (by simp)]; exact ih
  | new a k w e d _ ih => unfold loop_; rw [getD_at.2 a]; simp only [k]; rw [if_pos ((word_iff _).2 w), e, if_pos (fun h => d h.symm), map_noted]; exact ih
  | tuple a k e _ ih => unfold loop_; rw [getD_at.2 a]; simp only [k, e]; exact ih
  | tupleFails a k e => unfold loop_; rw [getD_at.2 a]; simp only [k, e]
  | tupleDeep a k e => unfold loop_; rw [getD_at.2 a]; simp only [k, e]
  | listFails a k e => unfold loop_; rw [getD_at.2 a]; simp only [k, e]
  | setDeep a k e f => unfold loop_; rw [getD_at.2 a]; simp only [k, e, put_fun, f]
  | setFails a k e f => unfold loop_; rw [getD_at.2 a]; simp only [k, e, put_fun, f]
  | setSame a k e f h _ ih => unfold loop_; rw [getD_at.2 a]; simp only [k, e, put_fun, f]; rw [if_neg h]; exact ih
  | setNewFails a k e f g => unfold loop_; rw [getD_at.2 a]; simp only [k, e, put_fun, f]; rw [if_pos trivial, g]
  | setNew a k e f g _ ih => unfold loop_; rw [getD_at.2 a]; simp only [k, e, put_fun, f]; rw [if_pos trivial, g, map_noted]; exact ih

theorem and7 (n : Nat) : n &&& 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3
theorem entry_ok (units : List Unit2) : ∀ n i, i + n = units.length → (∀ j, j < i → ∀ u, units[j]? = some u → ¬Traceable u) → FirstTraceable units (entry_ units n i)
  | 0, i, e, h => ⟨by rw [entry_]; omega, fun u a => by rw [entry_, List.getElem?_eq_none (by omega)] at a; (cases a), h⟩
  | n + 1, i, e, h => by
    have g : units[i]? = some (units.getD i (0, 0)) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [entry_, and7]
    by_cases c : (units.getD i (0, 0)).1 = 128 ∧ (units.getD i (0, 0)).2 % 8 ≠ 4
    · rw [if_pos c]; exact ⟨by omega, fun u a => by rw [g] at a; cases a; exact c, h⟩
    · rw [if_neg c]
      refine entry_ok units n (i + 1) (by omega) fun j hj u a => ?_
      by_cases x : j = i
      · subst x; rw [g] at a; cases a; exact c
      · exact h j (by omega) u a
theorem first_one {units : List Unit2} {j k : Nat} (a : FirstTraceable units j) (b : FirstTraceable units k) : j = k := by
  have one : ∀ {j k : Nat}, FirstTraceable units j → FirstTraceable units k → ¬j < k := fun {j k} a b h => by
    have hj : j < units.length := Nat.lt_of_lt_of_le h b.1
    exact b.2.2 j h _ (List.getElem?_eq_getElem hj) (a.2.1 _ (List.getElem?_eq_getElem hj))
  have := one a b; have := one b a; omega
theorem init_ok (co : O) (con : Con O) (s : St O S) (k : Nat) (h : (s.tup con.lnames).length = (s.byt con.lkinds).length) (f : FirstTraceable (unitsOf (s.byt con.code)) k) :
    let stacksize := if con.stacksize = 0 then 1 else con.stacksize
    let kinds := s.byt con.lkinds
    let file := W.intern con.filename s.out
    let name := W.intern con.name file.2
    let qualname := W.intern con.qualname name.2
    let units := unitsOf (s.byt con.code)
    init_ W co con s = ({ con with stacksize := stacksize }, W.notify .create co ⟨s.tup, s.byt, fun o => if o = co then some
      { consts := con.consts, names := con.names, exctable := con.exctable, flags := con.flags, argcount := con.argcount, posonly := con.posonly, kwonly := con.kwonly, stacksize := stacksize, firstlineno := con.firstlineno
        nlocalsplus := kinds.length, framesize := ((kinds.length + stacksize + 10 : Int) + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
        nlocals := howMany kinds (·.testBit 5), ncellvars := howMany kinds (·.testBit 6), nfreevars := howMany kinds fun k => k.testBit 7 && !k.testBit 6 && !k.testBit 5
        version := s.version, lnames := con.lnames, lkinds := con.lkinds, filename := file.1, name := name.1, qualname := qualname.1, linetable := con.linetable, extras := true
        firsttraceable := k, units := W.quicken units units.length (W.special qualname.2) con.flags } else s.code o,
      if s.version = 0 then 0 else (s.version + 1) % 4294967296, qualname.2⟩) := by
  have c : Cln.counts_ (s.byt con.lkinds).length (s.byt con.lkinds) (some 0) (some 0) (some 0) = _ := Cln.law.counts (s.byt con.lkinds).length (s.byt con.lkinds) (some 0) (some 0) (some 0) (Nat.le_refl _)
  rw [List.take_length] at c
  have e := first_one (entry_ok (unitsOf (s.byt con.code)) (unitsOf (s.byt con.code)).length 0 (by omega) fun j hj => absurd hj (Nat.not_lt_zero j)) f
  have v : (if s.version ≠ 0 then (s.version + 1) % 2 ^ 32 else s.version) = if s.version = 0 then 0 else (s.version + 1) % 4294967296 := by
    by_cases v : s.version = 0
    · rw [if_neg (by simp [v]), if_pos v, v]
    · rw [if_pos v, if_neg v]
  unfold init_
  dsimp only
  by_cases z : con.stacksize = 0
  · simp only [if_pos z]; rw [h, c, e, v]; rfl
  · simp only [if_neg z]; rw [h, c, e, v]; rfl
end
section
variable {O S : Type} [DecidableEq O] {W : World O S}
theorem made_one {i : O → Con O → St O S → Con O × St O S} {con : Con O} {s : St O S} {r r' : Option (Except Err O × St O S)} (a : Made W i con s r) (b : Made W i con s r') : r = r' := by
  unfold Made at a b
  dsimp only at a b
  cases h : (W.newCode ((s.byt con.code).length / 2) s.out).1 with
  | none => exact (a.1 h).trans (b.1 h).symm
  | some co => exact (a.2 co h).trans (b.2 co h).symm
theorem made_ok (con : Con O) (s : St O S) : Made W (init_ W) con s (match W.newCode ((s.byt con.code).length / 2) s.out with
      | (none, x) => some (.error Cln.memory, { s with out := x })
      | (some co, x) => some (.ok co, (init_ W co con { s with out := x }).2)) := by
  unfold Made
  generalize W.newCode ((s.byt con.code).length / 2) s.out = q
  obtain ⟨q, x⟩ := q
  exact ⟨fun h => by cases h; rfl, fun co h => by cases h; rfl⟩
end
theorem law : Law fns where
  consts W t m s := ⟨rfl, fun n => loop_ok (W := W) (consts_ W n) t _ m s⟩
  internCode W depth con s := by
    dsimp only [fns]
    unfold internCode_
    try dsimp only
    generalize W.strings con.names s = a
    obtain ⟨a, s1⟩ := a
    cases a with
    | error e => exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
    | ok u =>
      refine ⟨fun _ _ h => by (cases h), fun s1' h => ?_⟩
      cases h
      dsimp only
      cases consts_ W depth con.consts none s1 with
      | none => exact ⟨fun _ => rfl, fun _ _ _ h => by (cases h), fun _ _ h => by cases h⟩
      | some b =>
        obtain ⟨b, m, s2⟩ := b
        cases b with
        | error e => exact ⟨fun h => by (cases h), fun _ _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
        | ok u => exact ⟨fun h => by (cases h), fun _ _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  init W co con s k h f := init_ok (W := W) co con s k h f
  new W depth con s := by
    dsimp only [fns]
    unfold new_
    try dsimp only
    cases internCode_ W depth con s with
    | none => exact ⟨fun _ => rfl, fun _ _ h => by (cases h), fun _ h => by cases h⟩
    | some a =>
      obtain ⟨a, s1⟩ := a
      cases a with
      | error e => exact ⟨fun h => by (cases h), fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
      | ok u =>
        refine ⟨fun h => by (cases h), fun _ _ h => by (cases h), fun s1' h => ?_⟩
        cases h
        dsimp only
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [if_neg (by rw [h]; decide)]; exact made_ok con s1
        · rw [if_pos h]
          generalize W.removeColumns con.linetable s1 = q
          obtain ⟨q, s2⟩ := q
          cases q with
          | error e => exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
          | ok l => exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; exact made_ok { con with linetable := l } s2⟩
  empty W depth filename funcname firstlineno s := by
    dsimp only [fns]
    unfold empty_
    try dsimp only
    rcases W.emptyTuple s.out with ⟨_ | a, x1⟩
    · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rcases W.fromString funcname x1 with ⟨e | b, x2⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rcases W.decodeFS filename x2 with ⟨e | c, x3⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rw [show assert0 = [128, 0, 0, 0, 80, 0, 103, 1] from rfl, show lines0 = [235, 0] from rfl]
    rcases W.newBytes [128, 0, 0, 0, 80, 0, 103, 1] x3 with ⟨_ | d, x4⟩
    · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rcases W.newBytes [235, 0] x4 with ⟨_ | l, x5⟩
    · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    exact ⟨fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩

/-! The laws leave one answer; for a function that calls another one, when this one is the function as it is written. -/
section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
theorem consts_det : ∀ n, F.consts W n = consts_ W n
  | 0 => by funext t m s; exact (q.consts W t m s).1
  | n + 1 => by
    funext t m s
    have h := (q.consts W t m s).2 n
    rw [consts_det n] at h
    exact interned_one h
theorem internCode_det (depth : Nat) (con : Con O) (s : St O S) : F.internCode W depth con s = internCode_ W depth con s := by
  have a := q.internCode W depth con s; have b := law.internCode W depth con s
  dsimp only at a b
  rw [show fns.consts W depth = consts_ W depth from rfl] at b
  rw [consts_det q W depth] at a
  rcases h : W.strings con.names s with ⟨e | u, s1⟩
  · exact (a.1 _ _ h).trans (b.1 _ _ h).symm
  · have a := a.2 _ h; have b := b.2 _ h
    rcases h : consts_ W depth con.consts none s1 with _ | ⟨e | u, m, s2⟩
    · exact (a.1 h).trans (b.1 h).symm
    · exact (a.2.1 _ _ _ h).trans (b.2.1 _ _ _ h).symm
    · exact (a.2.2 _ _ h).trans (b.2.2 _ _ h).symm
theorem init_det (co : O) (con : Con O) (s : St O S) (h : (s.tup con.lnames).length = (s.byt con.lkinds).length) : F.init W co con s = init_ W co con s := by
  have f := entry_ok (unitsOf (s.byt con.code)) (unitsOf (s.byt con.code)).length 0 (by omega) fun j hj => absurd hj (Nat.not_lt_zero j)
  exact (q.init W co con s _ h f).trans (law.init W co con s _ h f).symm
theorem new_det (i : F.init W = init_ W) (depth : Nat) (con : Con O) (s : St O S) : F.new W depth con s = new_ W depth con s := by
  have a := q.new W depth con s; have b := law.new W depth con s
  dsimp only at a b
  rw [show fns.internCode W depth con s = internCode_ W depth con s from rfl, show fns.init W = init_ W from rfl] at b
  rw [internCode_det q W depth con s, i] at a
  rcases h : internCode_ W depth con s with _ | ⟨e | u, s1⟩
  · exact (a.1 h).trans (b.1 h).symm
  · exact (a.2.1 _ _ h).trans (b.2.1 _ _ h).symm
  · have a := a.2.2 _ h; have b := b.2.2 _ h
    cases r : W.ranges s1.out with
    | true => exact made_one (a.1 r) (b.1 r)
    | false =>
      have a := a.2 r; have b := b.2 r
      rcases h : W.removeColumns con.linetable s1 with ⟨e | l, s2⟩
      · exact (a.1 _ _ h).trans (b.1 _ _ h).symm
      · exact made_one (a.2 _ _ h) (b.2 _ _ h)
theorem empty_det (n : ∀ depth, F.new W depth = new_ W depth) (depth : Nat) (filename funcname : List Nat) (line : Int) (s : St O S) : F.empty W depth filename funcname line s = empty_ W depth filename funcname line s := by
  have a := q.empty W depth filename funcname line s; have b := law.empty W depth filename funcname line s
  dsimp only at a b
  rw [show fns.new W depth = new_ W depth from rfl] at b
  rw [n] at a
  rcases h : W.emptyTuple s.out with ⟨_ | t, x1⟩
  · exact (a.1 _ h).trans (b.1 _ h).symm
  have a := a.2 _ _ h; have b := b.2 _ _ h
  rcases h : W.fromString funcname x1 with ⟨e | f, x2⟩
  · exact (a.1 _ _ h).trans (b.1 _ _ h).symm
  have a := a.2 _ _ h; have b := b.2 _ _ h
  rcases h : W.decodeFS filename x2 with ⟨e | g, x3⟩
  · exact (a.1 _ _ h).trans (b.1 _ _ h).symm
  have a := a.2 _ _ h; have b := b.2 _ _ h
  rcases h : W.newBytes [128, 0, 0, 0, 80, 0, 103, 1] x3 with ⟨_ | c, x4⟩
  · exact (a.1 _ h).trans (b.1 _ h).symm
  have a := a.2 _ _ h; have b := b.2 _ _ h
  rcases h : W.newBytes [235, 0] x4 with ⟨_ | l, x5⟩
  · exact (a.1 _ h).trans (b.1 _ h).symm
  exact (a.2 _ _ h).trans (b.2 _ _ h).symm
end
end PyLean.CoreLibs.Cmk
