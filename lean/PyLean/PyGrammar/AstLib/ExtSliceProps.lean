import PyLean.PyGrammar.AstLib.ExtSlice

/-!
# What `ExtSlice.__new__` does (`Lib/ast.py:623-624`)
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- The `TypeError` for a bad keyword `k` of `Tuple(...)`. -/
def kwExn (k : String) : Exn :=
  typeErr (if tupleFields.contains k then "ast.Tuple got multiple values for argument " ++ kwRepr k
    else "ast.Tuple.__init__ got an unexpected keyword argument " ++ kwRepr k)

/-- A keyword `Tuple(...)` refuses: a field name, or a name that is not an attribute. -/
def badKw (p : String × Ref) : Bool := tupleFields.contains p.1 || !exprAttributes.contains p.1

theorem assocSet_fresh (attrs : List (String × Ref)) (k : String) (v : Ref)
    (hk : k ∉ attrs.map Prod.fst) : Heap.assocSet attrs k v = attrs ++ [(k, v)] := by
  induction attrs with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    have hne : (k' == k) = false := by simp [Ne.symm hk.1]
    simp [Heap.assocSet, hne, ih hk.2]

theorem Heap.get_set_same (h : Heap) (r : Ref) (c : Cell) (hr : r < h.cells.length) :
    (h.set r c).get r = c := by
  simp [Heap.get, Heap.set, hr]

theorem Heap.set_set (h : Heap) (r : Ref) (c c' : Cell) : (h.set r c).set r c' = h.set r c' := by
  simp [Heap.set]

theorem Heap.set_get_self (h : Heap) (r : Ref) (hr : r < h.cells.length) : h.set r (h.get r) = h := by
  cases h with
  | mk cells classes =>
    simp only [Heap.set, Heap.get, Heap.mk.injEq, and_true]
    simp only at hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact List.set_getElem_self hr

theorem tupleKw_spec (t : Ref) (T : Nat) (rp : Res (List Nat)) (tr : Res Bool) :
    ∀ (kw : List (String × Ref)) (h : Heap) (attrs : List (String × Ref)),
    h.get t = .obj T attrs rp tr → t < h.cells.length → (h.cls T).props = [] →
    (kw.map Prod.fst).Nodup →
    (∀ k ∈ kw.map Prod.fst, k ∈ attrs.map Prod.fst → tupleFields.contains k = true) →
    tupleKw h t kw =
      match kw.find? badKw with
      | some (k, _) => .error (kwExn k)
      | none => .ok (h.set t (.obj T (attrs ++ kw) rp tr)) := by
  intro kw
  induction kw with
  | nil =>
    intro h attrs hg ht _ _ _
    simp only [tupleKw, List.find?_nil, List.append_nil]
    rw [← hg, Heap.set_get_self h t ht]
  | cons p rest ih =>
    intro h attrs hg ht hp hnd hov
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [tupleKw]
    by_cases hf : tupleFields.contains k = true
    · have hb : badKw (k, v) = true := by
        show (tupleFields.contains k || !exprAttributes.contains k) = true
        rw [hf]; rfl
      rw [if_pos hf]
      simp only [List.find?_cons, hb, kwExn, hf, ite_true]
    · have hf' : tupleFields.contains k = false := Bool.eq_false_iff.mpr hf
      by_cases ha : exprAttributes.contains k = true
      · have hb : badKw (k, v) = false := by
          show (tupleFields.contains k || !exprAttributes.contains k) = false
          rw [hf', ha]; rfl
        rw [if_neg hf, if_neg (by rw [ha]; decide)]
        simp only [List.find?_cons, hb]
        have hk : k ∉ attrs.map Prod.fst := by
          intro hm
          exact hf (hov k (by simp) hm)
        simp only [Heap.setattr, hg, hp, List.lookup_nil, assocSet_fresh attrs k v hk]
        have hg' : (h.set t (.obj T (attrs ++ [(k, v)]) rp tr)).get t = .obj T (attrs ++ [(k, v)]) rp tr :=
          Heap.get_set_same h t _ ht
        have ht' : t < (h.set t (.obj T (attrs ++ [(k, v)]) rp tr)).cells.length := by
          simp [Heap.set, ht]
        have hp' : ((h.set t (.obj T (attrs ++ [(k, v)]) rp tr)).cls T).props = [] := hp
        have hov' : ∀ k' ∈ rest.map Prod.fst, k' ∈ (attrs ++ [(k, v)]).map Prod.fst →
            tupleFields.contains k' = true := by
          intro k' hk' hm
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact hov k' (by simp [hk']) hm
          · subst hm; exact absurd hk' hnd.1
        rw [ih _ _ hg' ht' hp' hnd.2 hov']
        cases rest.find? badKw with
        | some q => rfl
        | none => simp [Heap.set_set]
      · have ha' : exprAttributes.contains k = false := Bool.eq_false_iff.mpr ha
        have hb : badKw (k, v) = true := by
          show (tupleFields.contains k || !exprAttributes.contains k) = true
          rw [hf', ha']; rfl
        rw [if_neg hf, if_pos (by rw [ha']; decide)]
        simp only [List.find?_cons, hb, kwExn, hf', Bool.false_eq_true, ite_false]

/-- `ExtSlice(dims, **kwargs)`, `Lib/ast.py:623-624`: `list(dims)` first (an exception it raises
propagates, and a `str`, `bytes` or user iterable may leave new cells behind before it); then,
when every keyword is an attribute name (`lineno`, `col_offset`, `end_lineno`, `end_col_offset`),
three new objects at the end of the heap: the list of the items, a new `Load` node, and a new
`Tuple` node (an instance of `ast.Tuple`, not of `ExtSlice`) whose `__dict__` is `elts` (that list),
`ctx` (that `Load`) and then the keywords in order, and the result is that `Tuple`; otherwise the
`TypeError` for the first keyword that is a field name (`elts`, `ctx`: "got multiple values") or not
an attribute ("unexpected keyword argument"). Hypotheses: `ast.Tuple` defines no data
descriptors (type invariant of the module's class), and the keyword names are distinct (they are
the keys of a `dict`). -/
def ExtSliceSpec : Prop :=
  ∀ (T L : Nat) (h : Heap) (dims : Ref) (kw : List (String × Ref)),
    (h.cls T).props = [] → (kw.map Prod.fst).Nodup →
    extSliceNew T L h dims kw =
      match iterItems h dims with
      | .error e => .error e
      | .ok (h1, xs) =>
        match kw.find? badKw with
        | some (k, _) => .error (kwExn k)
        | none =>
          let n := h1.cells.length
          .ok ({ h1 with cells := h1.cells ++ [.list xs, newNode L,
              .obj T ([("elts", n), ("ctx", n + 1)] ++ kw) (.err fuelExn) (.ok true)] }, n + 2)

theorem foldAlloc_classes {α : Type} (g : α → Cell) (s : List α) (acc : Heap × List Ref) :
    (s.foldl (fun (acc : Heap × List Ref) c =>
      let (h', x) := acc.1.alloc (g c); (h', acc.2 ++ [x])) acc).1.classes = acc.1.classes := by
  induction s generalizing acc with
  | nil => rfl
  | cons c s ih => simp only [List.foldl]; rw [ih]; rfl

theorem iterItems_classes (h : Heap) (r : Ref) (h' : Heap) (xs : List Ref)
    (e : iterItems h r = .ok (h', xs)) : h'.classes = h.classes := by
  unfold iterItems at e
  split at e
  · cases e; rfl
  · cases e; rfl
  · cases e; rfl
  · cases e; rfl
  · have := congrArg Prod.fst (Except.ok.inj e)
    simp only at this
    rw [← this]
    exact foldAlloc_classes (fun c => Cell.str [c]) _ (h, [])
  · have := congrArg Prod.fst (Except.ok.inj e)
    simp only at this
    rw [← this]
    exact foldAlloc_classes (fun (c : Nat) => Cell.int (c : Int)) _ (h, [])
  · split at e
    · split at e
      · cases e; rfl
      · cases e
    · cases e
  · cases e

/-- The heap after the three allocations, with the `Tuple` cell `c`. -/
def heap3 (h1 : Heap) (xs : List Ref) (L : Nat) (c : Cell) : Heap :=
  { cells := h1.cells ++ [Cell.list xs] ++ [newNode L] ++ [c], classes := h1.classes }

theorem heap3_get (h1 : Heap) (xs : List Ref) (L : Nat) (c : Cell) :
    (heap3 h1 xs L c).get (h1.cells.length + 1 + 1) = c := by
  simp only [heap3, Heap.get, List.append_assoc, List.singleton_append]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show h1.cells.length + 1 + 1 - h1.cells.length = 2 by omega]
  rfl

theorem heap3_set (h1 : Heap) (xs : List Ref) (L : Nat) (c c' : Cell) :
    (heap3 h1 xs L c).set (h1.cells.length + 1 + 1) c' = heap3 h1 xs L c' := by
  simp only [heap3, Heap.set, List.append_assoc, List.singleton_append]
  rw [List.set_append_right _ _ (by omega),
    show h1.cells.length + 1 + 1 - h1.cells.length = 2 by omega]
  rfl

theorem heap3_len (h1 : Heap) (xs : List Ref) (L : Nat) (c : Cell) :
    h1.cells.length + 1 + 1 < (heap3 h1 xs L c).cells.length := by
  simp [heap3]

theorem extSliceSpec_proven : ExtSliceSpec := by
  intro T L h dims kw hp hnd
  unfold extSliceNew
  have hcl := iterItems_classes h dims
  cases hi : iterItems h dims with
  | error e => rfl
  | ok q =>
    obtain ⟨h1, xs⟩ := q
    have hc1 : h1.classes = h.classes := hcl h1 xs hi
    simp only [bind, Except.bind, Heap.alloc, List.length_append, List.length_singleton]
    have hcls : ∀ c, ((heap3 h1 xs L c).cls T).props = [] := by
      intro c
      show (h1.classes.getD T default).props = []
      rw [hc1]; exact hp
    rw [show ({ cells := h1.cells ++ [Cell.list xs] ++ [newNode L] ++ [newNode T], classes := h1.classes } : Heap) = heap3 h1 xs L (newNode T) from rfl]
    have s1 : (heap3 h1 xs L (newNode T)).setattr (h1.cells.length + 1 + 1) "elts" h1.cells.length =
        .ok (heap3 h1 xs L (.obj T [("elts", h1.cells.length)] (.err fuelExn) (.ok true))) := by
      simp only [Heap.setattr, heap3_get, newNode, hcls, List.lookup_nil, heap3_set]
      rfl
    have s2 : (heap3 h1 xs L (.obj T [("elts", h1.cells.length)] (.err fuelExn) (.ok true))).setattr
        (h1.cells.length + 1 + 1) "ctx" (h1.cells.length + 1) =
        .ok (heap3 h1 xs L (.obj T [("elts", h1.cells.length), ("ctx", h1.cells.length + 1)]
          (.err fuelExn) (.ok true))) := by
      simp only [Heap.setattr, heap3_get, hcls, List.lookup_nil, heap3_set]
      rfl
    rw [s1]
    simp only
    rw [s2]
    simp only
    rw [tupleKw_spec _ T _ _ kw _ _ (heap3_get _ _ _ _) (heap3_len _ _ _ _) (hcls _) hnd
      (by intro k _ hm; simp at hm; rcases hm with hm | hm <;> subst hm <;> decide)]
    cases kw.find? badKw with
    | some p => obtain ⟨k, _⟩ := p; rfl
    | none =>
      simp only [heap3_set, pure, Except.pure]
      simp only [heap3, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

end PyLean.PyGrammar.AstLib
