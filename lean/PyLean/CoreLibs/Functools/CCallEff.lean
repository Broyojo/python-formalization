import PyLean.Core

/-! # `partial_vectorcall` (`Modules/_functoolsmodule.c:369-571`) with keys whose code changes the stored keywords while the call is made -/

namespace PyLean.CoreLibs.Functools.CCallEff

/-- What is asked outside. `W` is the world, in which are the partial object and all dictionaries; `E` exceptions, `O` objects, `D` dictionaries, `R` results. -/
structure Env (W E O D R : Type) where
  fn : W → O
  args : W → List O
  kw : W → D
  phcount : W → Nat
  isPh : O → Bool
  /-- `PyDict_GET_SIZE` -/
  size : D → W → Nat
  /-- `PyDict_Contains`: `__hash__` and `__eq__` of the key can be code. -/
  contains : D → O → W → Except E Bool × W
  /-- `PyDict_Copy` -/
  copy : D → W → D × W
  /-- `PyDict_SetItem`: `__hash__` and `__eq__` of the key once more -/
  setItem : D → O → O → W → Except E Unit × W
  /-- What `PyDict_Next` gives from the start to the end; no code runs -/
  items : D → W → List (O × O)
  /-- The call of the function with the positional arguments and the names with their values -/
  call : O → List O → List (O × O) → W → Except E R × W
/-- The result or the exception that comes out; the TypeError of this function with its text; or undefined behaviour: a write past the end of the tuple of names, or a call with cells that were never written -/
inductive Out (E R : Type) | res (r : Except E R) | typeError (m : String) | undefined
/-- The arguments of the call: `kwds` are `kwnames` with their values; `offset` is `PY_VECTORCALL_ARGUMENTS_OFFSET`. -/
structure Args (O : Type) where
  pos : List O
  kwds : List (O × O)
  offset : Bool
variable {W E O D R : Type}

/-! ## The body -/

def missing (p n : Nat) : String := "missing positional arguments in 'partial' call; expected at least " ++ toString p ++ ", got " ++ toString n
/-- `:463-489`: the copy with the merged values, if there is one, and the tail of the keywords that are not in the dictionary -/
def mergeKw (V : Env W E O D R) (kw : D) : List (O × O) → Option D → List (O × O) → W → Except E (Option D × List (O × O)) × W
  | [], m, tail, w => (.ok (m, tail), w)
  | (k, v) :: l, m, tail, w => match V.contains kw k w with
    | (.error e, w) => (.error e, w)
    | (.ok false, w) => mergeKw V kw l m (tail ++ [(k, v)]) w
    | (.ok true, w) =>
      let (d, w) := match m with | some d => (d, w) | none => V.copy kw w
      match V.setItem d k v w with
      | (.error e, w) => (.error e, w)
      | (.ok (), w) => mergeKw V kw l (some d) tail w
/-- `:508-513`: the cells of `tot_kwnames` with those of the stack; none for a write past the end -/
def writeAll : List (O × O) → Nat → List (Option (O × O)) → Option (List (Option (O × O)))
  | [], _, c => some c
  | p :: l, i, c => if i < c.length then writeAll l (i + 1) (c.set i (some p)) else none
/-- A NULL cell makes the call undefined. -/
def readAll : List (Option (O × O)) → Option (List (O × O))
  | [] => some []
  | none :: _ => none
  | some p :: l => (readAll l).map (p :: ·)
/-- `:532-553`: a placeholder takes the next argument; the rest goes behind. -/
def fill (isPh : O → Bool) : List O → List O → List O
  | [], rest => rest
  | p :: l, rest => if isPh p then match rest with | a :: rest => a :: fill isPh l rest | [] => p :: fill isPh l [] else p :: fill isPh l rest
abbrev CallF (W E O D R : Type) := Env W E O D R → Args O → W → Out E R × W
def vectorcall : CallF W E O D R := fun V a w =>
  let phcount := V.phcount w
  if a.pos.length < phcount then (.typeError (missing phcount a.pos.length), w) else
  let fn := V.fn w; let pargs := V.args w; let kw := V.kw w
  let nk := V.size kw w
  let call := fun pos kws w => let r := V.call fn pos kws w; ((.res r.1 : Out E R), r.2)
  let pos := if phcount ≠ 0 then fill V.isPh pargs a.pos else pargs ++ a.pos
  if nk = 0 then
    if a.pos.length + a.kwds.length = 0 then call pargs [] w
    else match pargs, a.offset with
      | [p], true => call (p :: a.pos) a.kwds w
      | _, _ => call pos a.kwds w
  else match mergeKw V kw a.kwds none [] w with
    | (.error e, w) => (.res (.error e), w)
    | (.ok (m, tail), w) =>
      let merges := a.kwds.length - tail.length
      let dict := if merges ≠ 0 then m.getD kw else kw
      match writeAll (V.items dict w) 0 (List.replicate nk none ++ tail.map some) with
      | none => (.undefined, w)
      | some cells => match readAll cells with
        | none => (.undefined, w)
        | some kws => call pos kws w

/-! ## What it does -/

mutual
/-- The keywords of the call, one after the other. `m` is the copy of the stored keywords, made when the first keyword is found in them. A keyword that is found is set in the copy; one that is not found goes to the tail. The question is always about the stored dictionary as it is then. -/
inductive Merge (V : Env W E O D R) (kw : D) : List (O × O) → Option D → W → Except E (Option D × List (O × O)) → W → Prop
  | done {m w} : Merge V kw [] m w (.ok (m, [])) w
  | raise {k v l m w e w1} (h : V.contains kw k w = (.error e, w1)) : Merge V kw ((k, v) :: l) m w (.error e) w1
  | new {k v l m w w1 r w2} (h : V.contains kw k w = (.ok false, w1)) (h1 : Merge V kw l m w1 r w2) : Merge V kw ((k, v) :: l) m w (r.map fun p => (p.1, (k, v) :: p.2)) w2
  | first {k v l w w1 r w2} (h : V.contains kw k w = (.ok true, w1)) (h1 : Put V kw k v l (V.copy kw w1).1 (V.copy kw w1).2 r w2) : Merge V kw ((k, v) :: l) none w r w2
  | again {k v l d w w1 r w2} (h : V.contains kw k w = (.ok true, w1)) (h1 : Put V kw k v l d w1 r w2) : Merge V kw ((k, v) :: l) (some d) w r w2
/-- One keyword is set in the copy `d`, then the others follow. -/
inductive Put (V : Env W E O D R) (kw : D) : O → O → List (O × O) → D → W → Except E (Option D × List (O × O)) → W → Prop
  | raise {k v l d w e w1} (h : V.setItem d k v w = (.error e, w1)) : Put V kw k v l d w (.error e) w1
  | next {k v l d w w1 r w2} (h : V.setItem d k v w = (.ok (), w1)) (h1 : Merge V kw l (some d) w1 r w2) : Put V kw k v l d w r w2
end
/-- The names and values that go to the function, for `n` stored keywords counted at the start, the items `S` of the dictionary at the end, and the tail: `S` and the tail, if there are `n` items; if there are more, they take the first cells of the tail; undefined if there are fewer, or too many. -/
def Kept (n : Nat) (S tail : List (O × O)) : Option (List (O × O)) → Prop
  | some l => n ≤ S.length ∧ S.length ≤ n + tail.length ∧ l = S ++ tail.drop (S.length - n)
  | none => S.length < n ∨ n + tail.length < S.length
/-- What `partial_new` (`:187-191`) and `__setstate__` (`:820-832`) see to: the count of placeholders is right, and the last argument is none. -/
def Good (V : Env W E O D R) (w : W) : Prop := V.phcount w = (V.args w).countP V.isPh ∧ ∀ p, (V.args w).getLast? = some p → V.isPh p = false
/-- **The law**, for a partial object that is `Good` -/
def CallIs (F : CallF W E O D R) : Prop := ∀ V a w, Good V w →
  let P := fill V.isPh (V.args w) a.pos
  (a.pos.length < V.phcount w → F V a w = (.typeError (missing (V.phcount w) a.pos.length), w)) ∧
  (V.phcount w ≤ a.pos.length →
    (V.size (V.kw w) w = 0 → F V a w = (.res (V.call (V.fn w) P a.kwds w).1, (V.call (V.fn w) P a.kwds w).2)) ∧
    (V.size (V.kw w) w ≠ 0 → ∃ r w1, Merge V (V.kw w) a.kwds none w r w1 ∧ match r with
      | .error e => F V a w = (.res (.error e), w1)
      | .ok (m, tail) => ∃ l, Kept (V.size (V.kw w) w) (V.items (m.getD (V.kw w)) w1) tail l ∧ match l with
        | some l => F V a w = (.res (V.call (V.fn w) P l w1).1, (V.call (V.fn w) P l w1).2)
        | none => F V a w = (.undefined, w1)))

theorem fill_none (f : O → Bool) : ∀ l r : List O, l.countP f = 0 → fill f l r = l ++ r
  | [], _, _ => rfl
  | p :: l, r, h => by
    rw [List.countP_cons] at h
    have h1 : f p = false := by cases hp : f p <;> simp_all
    have h2 : l.countP f = 0 := by omega
    unfold fill; rw [h1]; simp [fill_none f l r h2]
theorem merge_is (V : Env W E O D R) (kw : D) : ∀ (l : List (O × O)) (m : Option D) (t : List (O × O)) (w : W), ∃ r w1, Merge V kw l m w r w1 ∧ mergeKw V kw l m t w = (r.map fun p => (p.1, t ++ p.2), w1) ∧
    ∀ m' t', r = .ok (m', t') → t'.length ≤ l.length ∧ (t'.length = l.length → m' = m) ∧ (t'.length < l.length → m'.isSome)
  | [], m, t, w => ⟨_, _, .done, by simp [mergeKw, Except.map], by intro m' t' h; cases h; simp⟩
  | (k, v) :: l, m, t, w => by
    unfold mergeKw
    rcases h : V.contains kw k w with ⟨e | b, w1⟩
    · exact ⟨_, _, .raise h, rfl, by intro m' t' h; cases h⟩
    · cases b with
      | false =>
        obtain ⟨r, w2, h1, h2, h3⟩ := merge_is V kw l m (t ++ [(k, v)]) w1
        refine ⟨_, _, .new h h1, by dsimp only; rw [h2]; cases r <;> simp [Except.map], ?_⟩
        intro m' t' h4
        cases r with
        | error e => cases h4
        | ok p => cases h4; obtain ⟨a, b, c⟩ := h3 _ _ rfl; simp only [List.length_cons]; exact ⟨by omega, fun h => b (by omega), fun h => c (by omega)⟩
      | true =>
        have put : ∀ d w1, ∃ r w2, Put V kw k v l d w1 r w2 ∧ (match V.setItem d k v w1 with | (.error e, w) => (.error e, w) | (.ok (), w) => mergeKw V kw l (some d) t w) = (r.map fun p => (p.1, t ++ p.2), w2) ∧
            ∀ m' t', r = .ok (m', t') → t'.length ≤ l.length ∧ m'.isSome := by
          intro d w1
          rcases hs : V.setItem d k v w1 with ⟨e | ⟨⟩, w2⟩
          · exact ⟨_, _, .raise hs, rfl, by intro m' t' h; cases h⟩
          · obtain ⟨r, w3, h1, h2, h3⟩ := merge_is V kw l (some d) t w2
            refine ⟨_, _, .next hs h1, h2, ?_⟩
            intro m' t' h4
            obtain ⟨a, b, c⟩ := h3 _ _ h4
            refine ⟨a, ?_⟩
            by_cases h5 : t'.length = l.length
            · rw [b h5]; rfl
            · exact c (by omega)
        cases m with
        | none =>
          obtain ⟨r, w2, h1, h2, h3⟩ := put (V.copy kw w1).1 (V.copy kw w1).2
          refine ⟨_, _, .first h h1, h2, ?_⟩
          intro m' t' h4; obtain ⟨a, b⟩ := h3 _ _ h4; simp only [List.length_cons]; exact ⟨by omega, fun h => by omega, fun _ => b⟩
        | some d =>
          obtain ⟨r, w2, h1, h2, h3⟩ := put d w1
          refine ⟨_, _, .again h h1, h2, ?_⟩
          intro m' t' h4; obtain ⟨a, b⟩ := h3 _ _ h4; simp only [List.length_cons]; exact ⟨by omega, fun h => by omega, fun _ => b⟩
theorem write_is : ∀ (S : List (O × O)) (A B : List (Option (O × O))), writeAll S A.length (A ++ B) = if S.length ≤ B.length then some (A ++ S.map some ++ B.drop S.length) else none
  | [], A, B => by simp [writeAll]
  | p :: S, A, [] => by simp [writeAll]
  | p :: S, A, b :: B => by
    unfold writeAll
    rw [if_pos (by simp)]
    have h : (A ++ b :: B).set A.length (some p) = (A ++ [some p]) ++ B := by simp
    have h1 := write_is S (A ++ [some p]) B
    rw [List.length_append] at h1
    rw [h]
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1 ⊢
    rw [h1]
    by_cases h2 : S.length ≤ B.length
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]
theorem read_some : ∀ l : List (O × O), readAll (l.map some) = some l
  | [] => rfl
  | p :: l => by simp [readAll, read_some l]
theorem read_none : ∀ (l : List (O × O)) (n : Nat) (r : List (Option (O × O))), readAll (l.map some ++ (List.replicate (n + 1) none ++ r)) = none
  | [], n, r => by simp [List.replicate_succ, readAll]
  | p :: l, n, r => by simp only [List.map_cons, List.cons_append, readAll]; rw [read_none l n r]; rfl
/-- The writes and the reads, in closed form -/
theorem cells_is (n : Nat) (S tail : List (O × O)) : ∃ l, Kept n S tail l ∧ (writeAll S 0 (List.replicate n none ++ tail.map some)).bind readAll = l := by
  have h := write_is S [] (List.replicate n none ++ tail.map some)
  simp only [List.length_nil, List.nil_append] at h
  rw [h]
  simp only [List.length_append, List.length_replicate, List.length_map]
  by_cases h1 : S.length ≤ n + tail.length
  · rw [if_pos h1]
    simp only [Option.bind_some, List.drop_append, List.length_replicate, List.drop_replicate]
    by_cases h2 : n ≤ S.length
    · refine ⟨some _, ⟨h2, h1, rfl⟩, ?_⟩
      have : n - S.length = 0 := by omega
      rw [this, List.replicate_zero, List.nil_append, ← List.map_drop, ← List.map_append, read_some]
    · refine ⟨none, .inl (by omega), ?_⟩
      obtain ⟨m, hm⟩ : ∃ m, n - S.length = m + 1 := ⟨n - S.length - 1, by omega⟩
      rw [hm]; exact read_none _ _ _
  · rw [if_neg h1]; exact ⟨none, .inr (by omega), rfl⟩
theorem call_is : CallIs (W := W) (E := E) (O := O) (D := D) (R := R) vectorcall := by
  intro V a w ⟨hp, hlast⟩
  have hpos : (if V.phcount w ≠ 0 then fill V.isPh (V.args w) a.pos else V.args w ++ a.pos) = fill V.isPh (V.args w) a.pos := by
    by_cases h : V.phcount w = 0
    · rw [if_neg (by simpa using h), fill_none _ _ _ (by omega)]
    · rw [if_pos h]
  refine ⟨fun h => by unfold vectorcall; simp only [if_pos h], fun h => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩ <;> unfold vectorcall <;> dsimp only <;> rw [if_neg (by omega), hpos]
  · rw [if_pos h0]
    split
    · rename_i h1
      have h2 : a.pos = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h3 : a.kwds = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h2, h3, fill_none _ _ _ (by rw [h2] at h; simp at h; omega), List.append_nil]
    · split
      · rename_i p h1 _
        have hx : V.isPh p = false := hlast p (by rw [h1]; rfl)
        have h4 : fill V.isPh (V.args w) a.pos = p :: a.pos := by rw [h1, fill_none _ _ _ (by simp [hx])]; rfl
        rw [h4]
      · rfl
  · rw [if_neg h0]
    obtain ⟨r, w1, h1, h2, h3⟩ := merge_is V (V.kw w) a.kwds none [] w
    refine ⟨r, w1, h1, ?_⟩
    rw [h2]
    cases r with
    | error e => rfl
    | ok p =>
      obtain ⟨m, tail⟩ := p
      obtain ⟨b1, b2, b3⟩ := h3 _ _ rfl
      simp only [Except.map, List.nil_append]
      have hd : (if a.kwds.length - tail.length ≠ 0 then m.getD (V.kw w) else V.kw w) = m.getD (V.kw w) := by
        by_cases h4 : tail.length = a.kwds.length
        · rw [b2 h4]; simp
        · rw [if_pos (by omega)]
      rw [hd]
      obtain ⟨l, c1, c2⟩ := cells_is (V.size (V.kw w) w) (V.items (m.getD (V.kw w)) w1) tail
      refine ⟨l, c1, ?_⟩
      rcases h5 : writeAll (V.items (m.getD (V.kw w)) w1) 0 (List.replicate (V.size (V.kw w) w) none ++ tail.map some) with _ | cells <;> rw [h5] at c2
      · subst c2; rfl
      · simp only [Option.bind_some] at c2; dsimp only; rw [c2]; cases l <;> rfl

mutual
theorem merge_det {V : Env W E O D R} {kw l m w r w1 r' w2} (h : Merge V kw l m w r w1) (h' : Merge V kw l m w r' w2) : r = r' ∧ w1 = w2 := by
  match h with
  | .done => cases h'; exact ⟨rfl, rfl⟩
  | .raise h => cases h' with
    | raise h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    | new h' _ => rw [h] at h'; cases h'
    | first h' _ => rw [h] at h'; cases h'
    | again h' _ => rw [h] at h'; cases h'
  | .new h h1 => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | new h' h2 => rw [h] at h'; cases h'; obtain ⟨rfl, rfl⟩ := merge_det h1 h2; exact ⟨rfl, rfl⟩
    | first h' _ => rw [h] at h'; cases h'
    | again h' _ => rw [h] at h'; cases h'
  | .first h h1 => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | new h' _ => rw [h] at h'; cases h'
    | first h' h2 => rw [h] at h'; cases h'; exact put_det h1 h2
  | .again h h1 => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | new h' _ => rw [h] at h'; cases h'
    | again h' h2 => rw [h] at h'; cases h'; exact put_det h1 h2
theorem put_det {V : Env W E O D R} {kw k v l d w r w1 r' w2} (h : Put V kw k v l d w r w1) (h' : Put V kw k v l d w r' w2) : r = r' ∧ w1 = w2 := by
  match h with
  | .raise h => cases h' with
    | raise h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    | next h' _ => rw [h] at h'; cases h'
  | .next h h1 => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | next h' h2 => rw [h] at h'; cases h'; exact merge_det h1 h2
end
theorem kept_det {n : Nat} {S t : List (O × O)} {l l'} (h : Kept n S t l) (h' : Kept n S t l') : l = l' := by
  cases l <;> cases l' <;> simp only [Kept] at h h' <;> first | rfl | (exfalso; omega) | (rw [h.2.2, h'.2.2])
/-- The law leaves nothing open. -/
theorem call_det {F G : CallF W E O D R} (hF : CallIs F) (hG : CallIs G) (V : Env W E O D R) (a : Args O) (w : W) (h : Good V w) : F V a w = G V a w := by
  obtain ⟨a1, a2⟩ := hF V a w h
  obtain ⟨b1, b2⟩ := hG V a w h
  by_cases h1 : a.pos.length < V.phcount w
  · rw [a1 h1, b1 h1]
  · obtain ⟨a3, a4⟩ := a2 (by omega)
    obtain ⟨b3, b4⟩ := b2 (by omega)
    by_cases h2 : V.size (V.kw w) w = 0
    · rw [a3 h2, b3 h2]
    · obtain ⟨r, w1, m, c⟩ := a4 h2
      obtain ⟨r', w2, m', c'⟩ := b4 h2
      obtain ⟨rfl, rfl⟩ := merge_det m m'
      cases r with
      | error e => exact c.trans c'.symm
      | ok p =>
        obtain ⟨l, k, c⟩ := c
        obtain ⟨l', k', c'⟩ := c'
        obtain rfl := kept_det k k'
        cases l <;> exact c.trans c'.symm

/-! ## Without code in the keys: the value -/

section
variable {K X : Type} [DecidableEq K]
/-- Keys and values are objects `K ⊕ X`; a world is the stored keywords and the copy. The dictionaries are association lists: a key that is there keeps its place. -/
def setL (k x : O) [DecidableEq O] : List (O × O) → List (O × O)
  | [] => [(k, x)]
  | p :: l => if p.1 = k then (p.1, x) :: l else p :: setL k x l
/-- The partial object of a function `f`, arguments and stored keywords, whose keys run no code; `call` is any function. -/
def plain [DecidableEq O] (f : O) (args : List O) (isPh : O → Bool) (kw : List (O × O)) (call : O → List O → List (O × O) → Except E R) : Env (List (O × O)) E O Bool R where
  fn _ := f
  args _ := args
  kw _ := false
  phcount _ := args.countP isPh
  isPh := isPh
  size d w := (if d then w else kw).length
  contains d k w := (.ok ((if d then w else kw).any (·.1 = k)), w)
  copy d w := (true, if d then w else kw)
  setItem _ k v w := (.ok (), setL k v w)
  items d w := if d then w else kw
  call f p l w := (call f p l, w)
/-- The value that the call gives last for the key `k`, else `v` -/
def last [DecidableEq O] (l : List (O × O)) (k v : O) : O := l.foldl (fun v p => if p.1 = k then p.2 else v) v
/-- **The value**: too few arguments for the placeholders are a TypeError. Else the function is called once, with the stored arguments, where each placeholder has the next argument of the call, and the rest behind; and with the stored keywords in their order, each with the value of the call if the call has it, then the other keywords of the call in their order. What the function gives or raises comes out. -/
def Plain : Prop := ∀ (E O R : Type) [DecidableEq O] (f : O) (args : List O) (isPh : O → Bool) (kw : List (O × O)) (call : O → List O → List (O × O) → Except E R) (a : Args O) (w : List (O × O)),
  (∀ p, args.getLast? = some p → isPh p = false) → (kw.map (·.1)).Nodup →
  (vectorcall (plain f args isPh kw call) a w).1 = if a.pos.length < args.countP isPh then .typeError (missing (args.countP isPh) a.pos.length)
    else .res (call f (fill isPh args a.pos) (kw.map (fun p => (p.1, last a.kwds p.1 p.2)) ++ a.kwds.filter fun p => !kw.any (·.1 = p.1)))
end

theorem setL_is [DecidableEq O] (k v : O) : ∀ l : List (O × O), (l.map (·.1)).Nodup → l.any (·.1 = k) = true → setL k v l = l.map fun p => (p.1, if k = p.1 then v else p.2)
  | [], _, h => by simp at h
  | p :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold setL
    by_cases hp : p.1 = k
    · rw [if_pos hp]
      have : ∀ q ∈ l, ¬k = q.1 := fun q hq h1 => hn.1 (by rw [hp, h1]; exact List.mem_map_of_mem hq)
      simp only [List.map_cons, if_pos hp.symm, List.cons.injEq, true_and]
      conv => lhs; rw [← List.map_id l]
      exact List.map_congr_left fun q hq => by simp [if_neg (this q hq)]
    · rw [if_neg hp]
      have h1 : l.any (·.1 = k) = true := by simpa [hp] using h
      simp only [List.map_cons, if_neg (Ne.symm hp)]
      rw [setL_is k v l hn.2 h1]
theorem plain_merge [DecidableEq O] (f : O) (args : List O) (isPh : O → Bool) (kw : List (O × O)) (call : O → List O → List (O × O) → Except E R) (hn : (kw.map (·.1)).Nodup) :
    ∀ (l : List (O × O)) (m : Option Bool) (w c : List (O × O)), (m = none ∧ c = kw ∨ m = some true ∧ w = c) → c.map (·.1) = kw.map (·.1) →
      ∃ m' w', Merge (plain f args isPh kw call) false l m w (.ok (m', l.filter fun p => !kw.any (·.1 = p.1))) w' ∧
        (if m'.getD false then w' else kw) = c.map fun p => (p.1, last l p.1 p.2)
  | [], m, w, c, h, _ => ⟨m, w, .done, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [last]⟩
  | (k, v) :: l, m, w, c, h, hk => by
    have hc : (plain f args isPh kw call).contains false k w = (.ok (kw.any (·.1 = k)), w) := by simp [plain]
    cases hb : kw.any (·.1 = k) with
    | false =>
      obtain ⟨m', w', h1, h2⟩ := plain_merge f args isPh kw call hn l m w c h hk
      refine ⟨m', w', ?_, ?_⟩
      · have := Merge.new (v := v) (hc.trans (by rw [hb])) h1
        simpa [List.filter_cons, hb, Except.map] using this
      · rw [h2]; apply List.map_congr_left; intro p hp
        have hne : ¬k = p.1 := fun h3 => by
          have h4 : k ∈ kw.map (·.1) := by rw [← hk, h3]; exact List.mem_map_of_mem hp
          obtain ⟨q, hq, h5⟩ := List.mem_map.1 h4
          have : kw.any (·.1 = k) = true := List.any_eq_true.2 ⟨q, hq, by simpa using h5⟩
          rw [hb] at this; cases this
        simp [last, hne]
    | true =>
      have hcn : (c.map (·.1)).Nodup := by rw [hk]; exact hn
      have hca : c.any (·.1 = k) = true := by
        obtain ⟨q, hq, h5⟩ := List.any_eq_true.1 hb
        have h4 : k ∈ c.map (·.1) := by rw [hk]; exact List.mem_map.2 ⟨q, hq, by simpa using h5⟩
        obtain ⟨q', hq', h6⟩ := List.mem_map.1 h4
        exact List.any_eq_true.2 ⟨q', hq', by simpa using h6⟩
      obtain ⟨m', w', h1, h2⟩ := plain_merge f args isPh kw call hn l (some true) (setL k v c) (setL k v c) (.inr ⟨rfl, rfl⟩) (by rw [setL_is k v c hcn hca, ← hk]; simp)
      have hf : ((k, v) :: l).filter (fun p => !kw.any (·.1 = p.1)) = l.filter fun p => !kw.any (·.1 = p.1) := by rw [List.filter_cons]; simp [hb]
      refine ⟨m', w', ?_, ?_⟩
      · rw [hf]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .first (hc.trans (by rw [hb])) (.next (w1 := setL k v c) (by simp [plain]) h1)
        · exact .again (hc.trans (by rw [hb])) (.next (w1 := setL k v w) (by simp [plain]) h1)
      · rw [h2, setL_is k v c hcn hca]; simp [last]
theorem plain_proven : Plain := by
  intro E O R _ f args isPh kw call a w hl hn
  obtain ⟨h1, h2⟩ := call_is (plain f args isPh kw call) a w ⟨rfl, hl⟩
  split
  · rename_i h; rw [h1 h]; rfl
  · rename_i h
    obtain ⟨h3, h4⟩ := h2 (by simpa [plain] using h)
    by_cases h0 : kw = []
    · subst h0
      rw [h3 (by simp [plain])]
      have hx : a.kwds.filter (fun p => !([] : List (O × O)).any (·.1 = p.1)) = a.kwds := List.filter_eq_self.2 (by simp)
      rw [hx]; rfl
    · obtain ⟨r, w1, m, c⟩ := h4 (by simpa [plain] using h0)
      obtain ⟨m', w', m1, c1⟩ := plain_merge f args isPh kw call hn a.kwds none w kw (.inl ⟨rfl, rfl⟩) rfl
      obtain ⟨rfl, rfl⟩ := merge_det m m1
      dsimp only at c
      obtain ⟨l, k, c⟩ := c
      have hi : (plain f args isPh kw call).items (m'.getD ((plain f args isPh kw call).kw w)) w1 = kw.map fun p => (p.1, last a.kwds p.1 p.2) := c1
      rw [hi] at k
      have hs : (plain f args isPh kw call).size ((plain f args isPh kw call).kw w) w = kw.length := by simp [plain]
      rw [hs] at k
      obtain rfl := kept_det (l' := some (kw.map (fun p => (p.1, last a.kwds p.1 p.2)) ++ a.kwds.filter fun p => !kw.any (·.1 = p.1))) k ⟨by simp, by simp, by simp⟩
      dsimp only at c
      rw [c]; rfl

/-! ## Wrong functions -/

/-- Placeholder is 0. The stored keyword is 1 with the value 11. The question for the key 6 raises; that for the key 7 adds the keyword 7 to the stored ones; setting the key 1 to 66 raises. The world: the stored keywords, the copy, the number of calls. -/
def V0 (args : List Nat) (kw : List (Nat × Nat)) : Env (List (Nat × Nat) × List (Nat × Nat) × Nat) String Nat Bool (List Nat × List (Nat × Nat)) where
  fn _ := 100
  args _ := args
  kw _ := false
  phcount _ := args.countP (· = 0)
  isPh := (· = 0)
  size d w := (if d then w.2.1 else w.1).length
  contains d k w := if k = 6 then (.error "6", w) else (.ok ((if d then w.2.1 else w.1).any (·.1 = k)), if k = 7 then (setL 7 77 w.1, w.2) else w)
  copy _ w := (true, w.1, w.1, w.2.2)
  setItem _ k v w := if v = 66 then (.error "66", w) else (.ok (), w.1, setL k v w.2.1, w.2.2)
  items d w := if d then w.2.1 else w.1
  call _ p l w := (.ok (p, l), w.1, w.2.1, w.2.2 + 1)
abbrev F0 := CallF (List (Nat × Nat) × List (Nat × Nat) × Nat) String Nat Bool (List Nat × List (Nat × Nat))
def see (x : Out String (List Nat × List (Nat × Nat)) × List (Nat × Nat) × List (Nat × Nat) × Nat) : Nat × String × List Nat × List (Nat × Nat) × Nat :=
  match x.1 with | .res (.ok r) => (0, "", r.1, r.2, x.2.2.2) | .res (.error e) => (1, e, [], [], x.2.2.2) | .typeError m => (2, m, [], [], x.2.2.2) | .undefined => (3, "", [], [], x.2.2.2)
theorem wrong_of {F : F0} (args : List Nat) (kw : List (Nat × Nat)) (a : Args Nat) (hl : ∀ p, args.getLast? = some p → decide (p = 0) = false) (h : see (F (V0 args kw) a (kw, [], 0)) ≠ see (vectorcall (V0 args kw) a (kw, [], 0))) : ¬CallIs F :=
  fun hF => h (by rw [call_det hF call_is _ _ _ ⟨rfl, hl⟩])
/-- The stored value wins. -/
def wStored : F0 := fun V => vectorcall { V with setItem := fun _ _ _ w => (.ok (), w) }
/-- A keyword that is set moves to the end. -/
def wMoves : F0 := fun V => vectorcall { V with setItem := fun _ k v w => (.ok (), w.1, w.2.1.filter (·.1 ≠ k) ++ [(k, v)], w.2.2) }
/-- The merged values go into the stored dictionary, not into a copy. -/
def wNoCopy : F0 := fun V => vectorcall { V with copy := fun d w => (d, w) }
/-- Placeholders are arguments like others. -/
def wPh : F0 := fun V => vectorcall { V with isPh := fun _ => false }
/-- Too few arguments are not an error. -/
def wFew : F0 := fun V => vectorcall { V with phcount := fun _ => 0 }
/-- An exception of the question means that the key is not there. -/
def wPass : F0 := fun V => vectorcall { V with contains := fun d k w => match V.contains d k w with | (.error _, w) => (.ok false, w) | r => r }
/-- An exception of setting the key is passed over. -/
def wSet : F0 := fun V => vectorcall { V with setItem := fun d k v w => match V.setItem d k v w with | (.error _, w) => (.ok (), w) | r => r }
/-- A keyword that code adds during the call is never seen: the count, the questions and the items are of the start. -/
def wStart : F0 := fun V a w => vectorcall { V with items := fun d w1 => if d then V.items d w1 else V.items d w, contains := fun d k w1 => ((V.contains d k w).1, w1) } a w
/-- The function is called twice. -/
def wTwice : F0 := fun V => vectorcall { V with call := fun f p l w => V.call f p l (V.call f p l w).2 }
def CallWrong : Prop := ¬CallIs wStored ∧ ¬CallIs wMoves ∧ ¬CallIs wNoCopy ∧ ¬CallIs wPh ∧ ¬CallIs wFew ∧ ¬CallIs wPass ∧ ¬CallIs wSet ∧ ¬CallIs wStart ∧ ¬CallIs wTwice
theorem callWrong_proven : CallWrong :=
  ⟨wrong_of [] [(1, 11)] ⟨[], [(1, 12)], false⟩ (by simp) (by decide +kernel), wrong_of [] [(1, 11), (2, 22)] ⟨[], [(1, 12)], false⟩ (by simp) (by decide +kernel), wrong_of [] [(1, 11)] ⟨[], [(1, 12)], false⟩ (by simp) (by decide +kernel),
   wrong_of [0, 5] [] ⟨[3], [], false⟩ (by simp) (by decide +kernel), wrong_of [0, 5] [] ⟨[], [], false⟩ (by simp) (by decide +kernel), wrong_of [] [(1, 11)] ⟨[], [(6, 12)], false⟩ (by simp) (by decide +kernel),
   wrong_of [] [(1, 11)] ⟨[], [(1, 66)], false⟩ (by simp) (by decide +kernel), wrong_of [] [(1, 11)] ⟨[], [(7, 12)], false⟩ (by simp) (by decide +kernel), wrong_of [] [] ⟨[], [], false⟩ (by simp) (by decide +kernel)⟩

/-- The entry -/
def Law : Prop := (∀ W E O D R : Type, CallIs (W := W) (E := E) (O := O) (D := D) (R := R) vectorcall ∧
    ∀ (F G : CallF W E O D R), CallIs F → CallIs G → ∀ V a w, Good V w → F V a w = G V a w) ∧ Plain
theorem law_proven : Law := ⟨fun _ _ _ _ _ => ⟨call_is, fun _ _ hF hG V a w h => call_det hF hG V a w h⟩, plain_proven⟩

end PyLean.CoreLibs.Functools.CCallEff
