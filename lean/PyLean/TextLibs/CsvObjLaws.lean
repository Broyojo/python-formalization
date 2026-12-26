import PyLean.TextLibs.CsvObjWorld

/-! What `DictReader` and `DictWriter` give, in the world of `CsvObjWorld.lean`: the bodies are run, for every input. -/

namespace PyLean.TextLibs.Csv.Obj.Real

open PyLean PyLean.CoreLibs.Functools.Eff

variable {K : Type}

/-! ### Dicts -/

/-- The value stored last under a key equal to `k`. -/
def lastOf (O : KOps K) (l : List (K × Cell K)) (k : K) : Option (Cell K) :=
  l.foldl (fun r p => if O.eq p.1 k then some p.2 else r) none

/-- The keys, each the first of its equals, in the order of the first ones. -/
def firstsOf (O : KOps K) (l : List (K × Cell K)) : List K :=
  l.foldl (fun ks p => if ks.any (O.eq · p.1) then ks else ks ++ [p.1]) []

/-- `__eq__` of the keys is an equivalence, which the docs require of hashable objects used together. -/
def KOps.Equiv (O : KOps K) : Prop :=
  (∀ a, O.eq a a = true) ∧ (∀ a b, O.eq a b = true → O.eq b a = true) ∧
  (∀ a b c, O.eq a b = true → O.eq b c = true → O.eq a c = true)

theorem get_put {O : KOps K} (h : O.Equiv) (k k' : K) (c : Cell K) : ∀ d : List (K × Cell K),
    get O (put O d k c) k' = if O.eq k k' then some c else get O d k'
  | [] => by cases hk : O.eq k k' <;> simp [put, get, hk]
  | (x, y) :: r => by
    have ih := get_put h k k' c r
    have h1 := h.2.2 x k k'
    have h2 := h.2.2 k x k'
    have h3 := h.2.1 x k
    have h4 := h.2.1 k k'
    have h5 := h.2.2 x k' k
    cases hx : O.eq x k <;> cases hk : O.eq k k' <;> cases hx' : O.eq x k' <;>
      simp_all [put, get, List.find?_cons]

theorem keys_put (O : KOps K) (k : K) (c : Cell K) : ∀ d : List (K × Cell K),
    (put O d k c).map (·.1) = if (d.map (·.1)).any (O.eq · k) then d.map (·.1) else d.map (·.1) ++ [k]
  | [] => rfl
  | (x, y) :: r => by
    have ih := keys_put O k c r
    cases hx : O.eq x k
    · simp only [put, hx, Bool.false_eq_true, if_false, List.map_cons, ih, List.any_cons, Bool.false_or]
      split <;> rfl
    · simp [put, hx]

theorem assign_err {O : KOps K} : ∀ (l d : List (K × Cell K)) (e : PyExc), firstErr O.hashD (l.map (·.1)) = some e →
    assign O d l = .error e
  | (k, c) :: r, d, e, h => by
    simp only [List.map_cons, firstErr] at h
    simp only [assign]
    cases hk : O.hashD k with
    | some e' => simp only [hk] at h; cases h; rfl
    | none => simp only [hk] at h; exact assign_err r _ e h

theorem assign_ok {O : KOps K} (h : O.Equiv) : ∀ (l d : List (K × Cell K)), firstErr O.hashD (l.map (·.1)) = none →
    ∃ d', assign O d l = .ok d' ∧
      (∀ k, get O d' k = l.foldl (fun r p => if O.eq p.1 k then some p.2 else r) (get O d k)) ∧
      d'.map (·.1) = l.foldl (fun ks p => if ks.any (O.eq · p.1) then ks else ks ++ [p.1]) (d.map (·.1))
  | [], d, _ => ⟨d, rfl, fun _ => rfl, rfl⟩
  | (k, c) :: r, d, hl => by
    simp only [List.map_cons, firstErr] at hl
    cases hk : O.hashD k with
    | some e => simp [hk] at hl
    | none =>
      simp only [hk] at hl
      obtain ⟨d', h1, h2, h3⟩ := assign_ok h r (put O d k c) hl
      refine ⟨d', by simp only [assign, hk, h1], fun k' => ?_, ?_⟩
      · rw [h2, get_put h]; rfl
      · rw [h3, keys_put]; rfl

/-- `dict(pairs)`: an unhashable key raises, the first one; otherwise a key has the value of the last pair with an equal key, and
the keys are the first ones, in order. -/
def AssignIs (O : KOps K) : Prop := ∀ l : List (K × Cell K),
  match firstErr O.hashD (l.map (·.1)) with
  | some e => assign O [] l = .error e
  | none => ∃ d, assign O [] l = .ok d ∧ (∀ k, get O d k = lastOf O l k) ∧ d.map (·.1) = firstsOf O l

theorem assign_is {O : KOps K} (h : O.Equiv) : AssignIs O := by
  intro l
  cases hl : firstErr O.hashD (l.map (·.1)) with
  | some e => exact assign_err l [] e hl
  | none => exact assign_ok h l [] hl

/-! ### The operations of the worlds -/

section
variable (O : KOps K) (s : S K)

theorem wr_fieldnames : (WR O).getattr .self "fieldnames" s = readerFieldnames (W0 O) .self s := rfl
theorem wr_reader : (WR O).getattr .self "reader" s = (.ok .rd, s) := rfl
theorem wr_line : (WR O).getattr .self "line_num" s = (.ok (.int s.line), s) := rfl
theorem wr_cur : (WR O).getattr .rd "line_num" s = (.ok (.int s.cur), s) := rfl
theorem wr_restkey : (WR O).getattr .self "restkey" s = (.ok (.el s.restkey), s) := rfl
theorem wr_restval : (WR O).getattr .self "restval" s = (.ok (.el s.restval), s) := rfl
theorem wr_setline (n : Nat) : (WR O).setattr .self "line_num" (.int n) s = (.ok (), { s with line := n }) := rfl
theorem wr_next (o : V K) : (WR O).next o s = next0 o s := rfl
theorem wr_stop (e : PyExc) : (WR O).isStop e = isStop e := rfl
theorem wr_truth (b : Bool) : (WR O).truth (.bool b) s = (.ok b, s) := rfl
theorem wr_eqInt (a b : Int) : (WR O).eq (.int a) (.int b) s = (.ok (.bool (a == b)), s) := rfl
theorem wr_eqRow (a : List K) : (WR O).eq (.row a) (.row []) s = (.ok (.bool a.isEmpty), s) := rfl
theorem wr_empty : (WR O).emptyList s = (.row [], s) := rfl
theorem wr_int (n : Int) : (WR O).int n = .int n := rfl
theorem wr_glob (g : String) : (WR O).glob g = .glob g := rfl
theorem wr_len (l : List K) : (WR O).len (.row l) s = (.ok l.length, s) := rfl
theorem wr_slice (l : List K) (n : Nat) : (WR O).sliceFrom (.row l) n s = (.ok (.row (l.drop n)), s) := rfl
theorem wr_iter (l : List K) : (WR O).iter (.row l) s = (.ok .it, { s with it := l }) := rfl
theorem wr_call (f : V K) (a : List (V K)) : (WR O).call f a [] s = call0 O f a s := rfl
theorem wr_setEl (k c : K) : (WR O).setitem .dict (.el k) (.el c) s = match O.hashD k with
    | some e => (.error e, s)
    | none => (.ok (), { s with d := put O s.d k (.el c) }) := rfl
theorem wr_setRow (k : K) (c : List K) : (WR O).setitem .dict (.el k) (.row c) s = match O.hashD k with
    | some e => (.error e, s)
    | none => (.ok (), { s with d := put O s.d k (.rest c) }) := rfl

theorem w0_names : (W0 O).getattr .self "_fieldnames" s = (.ok (namesV s), s) := rfl
theorem w0_fieldnames : (W0 O).getattr .self "fieldnames" s = (.ok (namesV s), s) := rfl
theorem w0_reader : (W0 O).getattr .self "reader" s = (.ok .rd, s) := rfl
theorem w0_cur : (W0 O).getattr .rd "line_num" s = (.ok (.int s.cur), s) := rfl
theorem w0_setline (n : Nat) : (W0 O).setattr .self "line_num" (.int n) s = (.ok (), { s with line := n }) := rfl
theorem w0_setnames (l : List K) : (W0 O).setattr .self "_fieldnames" (.row l) s = (.ok (), { s with names := some l }) := rfl
theorem w0_next (o : V K) : (W0 O).next o s = next0 o s := rfl
theorem w0_stop (e : PyExc) : (W0 O).isStop e = isStop e := rfl
theorem w0_none : (W0 O).none = V.none := rfl
theorem w0_sameNone : (W0 O).same V.none V.none = true := rfl
theorem w0_sameRow (l : List K) : (W0 O).same (.row l) V.none = false := rfl

end

/-! ### `DictReader` -/

theorem header_run (O : KOps K) (s : S K) : readerFieldnames (W0 O) .self s =
    match headerLaw s with
    | (some e, s) => (.error e, s)
    | (none, s) => (.ok (namesV s), s) := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
  cases names with
  | some l => rfl
  | none =>
    rcases events with _ | ⟨⟨e | r, l⟩, es⟩
    · rfl
    · have h : readHeader (W0 O) .self ⟨none, rk, rv, line, cur, ⟨.error e, l⟩ :: es, raises, written, d, it⟩ =
          (.error e, ⟨none, rk, rv, line, l, es, raises, written, d, it⟩) := rfl
      cases he : isStop e <;>
        simp only [readerFieldnames, bind_run, w0_names, namesV, w0_none, w0_sameNone, ↓reduceIte, tryE_run, h, w0_stop, he, headerLaw,
          pure_run, Bool.false_eq_true]
      rfl
    · rfl

theorem skip_run (O : KOps K) : ∀ (n : Nat) (row : List K) (s : S K), s.events.length < n →
    skipBlank (WR O) .self n (.row row) s =
      match skipLaw row s.events s.cur with
      | (.ok r, es, l) => (.ok (.row r), { s with events := es, cur := l })
      | (.error e, es, l) => (.error e, { s with events := es, cur := l })
  | n + 1, [], s, h => by
    rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
    cases events with
    | nil => simp only [ite_run, skipBlank, bind_run, fresh_run, wr_empty, wr_eqRow, wr_truth, List.isEmpty_nil, ↓reduceIte, wr_reader, wr_next,
        next0, skipLaw]
    | cons ev es =>
      rcases ev with ⟨e | r, l⟩
      · simp only [ite_run, skipBlank, bind_run, fresh_run, wr_empty, wr_eqRow, wr_truth, List.isEmpty_nil, ↓reduceIte, wr_reader, wr_next,
          next0, skipLaw]
      · have ih := skip_run O n r ⟨names, rk, rv, line, l, es, raises, written, d, it⟩ (by simpa using h)
        simp only [ite_run, skipBlank, bind_run, fresh_run, wr_empty, wr_eqRow, wr_truth, List.isEmpty_nil, ↓reduceIte, wr_reader, wr_next,
          next0, skipLaw, ih]
  | n + 1, a :: r, s, h => by
    simp only [ite_run, skipBlank, bind_run, fresh_run, wr_empty, wr_eqRow, wr_truth, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, pure_run, skipLaw]

/-- The state without the dict and the iterator, which only the body sees. -/
def S.obs (s : S K) : S K := { s with d := [], it := [] }

theorem fill_run (O : KOps K) : ∀ (n : Nat) (s : S K), s.it.length < n →
    ∃ d it, fillRest (WR O) .self .it .dict n s =
      match assign O s.d (s.it.map fun k => (k, .el s.restval)) with
      | .ok d => (.ok (), { s with d := d, it := it })
      | .error e => (.error e, { s with d := d, it := it })
  | n + 1, s, h => by
    rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
    cases it with
    | nil =>
      refine ⟨[], [], ?_⟩
      simp only [ite_run, fillRest, bind_run, tryE_run, wr_next, next0, wr_stop, stop, isStop, ↓reduceIte, pure_run, List.map_nil, assign]
    | cons k r =>
      cases hk : O.hashD k with
      | some e =>
        refine ⟨d, r, ?_⟩
        simp only [ite_run, fillRest, bind_run, tryE_run, wr_next, next0, pure_run, List.map_cons, assign, hk, wr_restval, wr_setEl]
      | none =>
        obtain ⟨d', it', ih⟩ := fill_run O n ⟨names, rk, rv, line, cur, events, raises, written, put O d k (.el rv), r⟩ (by simpa using h)
        refine ⟨d', it', ?_⟩
        simp only [ite_run, fillRest, bind_run, tryE_run, wr_next, next0, pure_run, List.map_cons, assign, hk, wr_restval, wr_setEl, ih]

theorem assign_append (O : KOps K) : ∀ (a b d : List (K × Cell K)), assign O d (a ++ b) =
    match assign O d a with
    | .ok d => assign O d b
    | .error e => .error e
  | [], _, _ => rfl
  | (k, c) :: r, b, d => by
    simp only [ite_run, List.cons_append, assign]
    cases O.hashD k <;> simp only [ite_run, assign_append O r]

theorem header_same {s : S K} {n : List K} (hn : s.names = some n) (hl : s.line = s.cur) : headerLaw s = (none, s) := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
  cases hn; cases hl; rfl

theorem header_line {s s' : S K} (h : headerLaw s = (none, s')) : s'.line = s'.cur := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
  unfold headerLaw at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem header_d (s : S K) (d : List (K × Cell K)) (it : List K) : headerLaw { s with d := d, it := it } =
    ((headerLaw s).1, { (headerLaw s).2 with d := d, it := it }) := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, _, _⟩
  cases names <;> try rfl
  rcases events with _ | ⟨⟨e | r, l⟩, es⟩ <;> try rfl
  cases he : isStop e <;> simp [headerLaw, he]

/-- `r` is the outcome `l` of a law: the same exception, or the dict, and the same state but for the dict and the iterator, which
only the body sees when it raises. -/
def GivesDict (r : Py (V K) × S K) (l : Py (List (K × Cell K)) × S K) : Prop :=
  ∃ d it, match l with
    | (.ok d', s) => r = (.ok .dict, { s with d := d', it := it })
    | (.error e, s) => r = (.error e, { s with d := d, it := it })

theorem row_run (O : KOps K) (fuel : Nat) (row : List K) (s : S K) (hf : ((dictLaw O row s).2.names.getD []).length < fuel) :
    GivesDict (rowDict (WR O) fuel .self (.row row) s) (dictLaw O row s) := by
  unfold dictLaw at hf ⊢
  simp only [rowDict, bind_run, wr_fieldnames, header_run]
  rcases hh : headerLaw s with ⟨_ | e, s1⟩
  · have hl := header_line hh
    rcases s1 with ⟨names, rk, rv, line, cur, events, raises, written, d1, it1⟩
    simp only at hl
    subst hl
    simp only [hh] at hf ⊢
    cases names with
    | none => exact ⟨d1, it1, rfl⟩
    | some n =>
      simp only [Option.getD_some] at hf
      simp only [namesV, wr_glob, wr_call, call0, ↓reduceIte, pairsOf, assign_append]
      cases ha : assign O [] ((n.zip row).map fun p => (p.1, Cell.el p.2)) with
      | error e => exact ⟨d1, it1, rfl⟩
      | ok d0 =>
        have h1 : ∀ d it, headerLaw (⟨some n, rk, rv, line, line, events, raises, written, d, it⟩ : S K) =
          (none, ⟨some n, rk, rv, line, line, events, raises, written, d, it⟩) := fun _ _ => rfl
        simp only [h1, wr_len, wr_fieldnames, header_run, namesV, ite_run]
        by_cases hlt : n.length < row.length
        · have : (n.length : Int) < row.length := by omega
          simp only [this, hlt, ↓reduceIte, bind_run, wr_slice, wr_restkey, wr_setRow, assign, pure_run]
          cases O.hashD rk with
          | some e => exact ⟨d0, it1, rfl⟩
          | none => exact ⟨d0, it1, rfl⟩
        · have h2 : ¬(n.length : Int) < row.length := by omega
          by_cases hgt : row.length < n.length
          · have h3 : (n.length : Int) > row.length := by omega
            simp only [h2, h3, hlt, ↓reduceIte, bind_run, wr_fieldnames, header_run, h1, namesV, wr_slice, wr_iter]
            obtain ⟨d', it', hr⟩ := fill_run O fuel ⟨some n, rk, rv, line, line, events, raises, written, d0, n.drop row.length⟩
              (by simp; omega)
            simp only [hr]
            cases assign O d0 _ with
            | error e => exact ⟨d', it', rfl⟩
            | ok d => exact ⟨d', it', rfl⟩
          · have h3 : ¬(n.length : Int) > row.length := by omega
            simp only [h2, h3, hlt, ↓reduceIte, pure_run, List.drop_of_length_le (Nat.le_of_not_lt hgt), List.map_nil, assign]
            exact ⟨d0, it1, rfl⟩
  · exact ⟨s1.d, s1.it, rfl⟩

theorem skip_events : ∀ (es : List (Event K)) (row : List K) (l : Nat), (skipLaw row es l).2.1.length ≤ es.length
  | [], [], _ => Nat.le_refl _
  | [], _ :: _, _ => Nat.le_refl _
  | _ :: _, _ :: _, _ => Nat.le_refl _
  | ⟨.error _, _⟩ :: es, [], _ => Nat.le_succ _
  | ⟨.ok r, l⟩ :: es, [], _ => Nat.le_succ_of_le (skip_events es r l)

theorem read_run (O : KOps K) (fuel : Nat) (s : S K) (h1 : s.events.length ≤ fuel)
    (h2 : ((readLaw O s).2.names.getD []).length < fuel) : GivesDict (readRow (WR O) fuel .self s) (readLaw O s) := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
  simp only [readRow, bind_run, wr_reader, wr_next, next0]
  unfold readLaw at h2 ⊢
  rcases events with _ | ⟨⟨e | r, l⟩, es⟩
  · exact ⟨d, it, rfl⟩
  · exact ⟨d, it, rfl⟩
  · simp only [wr_cur, wr_setline] at h2 ⊢
    rw [skip_run O fuel r ⟨names, rk, rv, l, l, es, raises, written, d, it⟩ h1]
    rcases hs : skipLaw r es l with ⟨e | row, es', l'⟩
    · simp only [hs]; exact ⟨d, it, rfl⟩
    · simp only [hs] at h2 ⊢
      exact row_run O fuel row _ h2

/-- `DictReader.__next__` over a list of names or `None`, and a reader of any rows and exceptions: its outcome is `nextLaw`, for
all fuel from some amount on, so no loop of it runs forever. -/
def DictReaderLaw : Prop := ∀ (K : Type) (O : KOps K) (s : S K), ∃ N, ∀ fuel ≥ N,
  GivesDict (readerNext (WR O) fuel .self s) (nextLaw O s)

theorem header_events {s s' : S K} {e : Option PyExc} (h : headerLaw s = (e, s')) : s'.events.length ≤ s.events.length := by
  rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
  unfold headerLaw at h
  split at h
  · next h1 h2 => cases h; simp only at h2; subst h2; exact Nat.le_succ _
  · next h1 h2 => simp only at h2; subst h2; split at h <;> cases h <;> exact Nat.le_succ _
  · cases h; exact Nat.le_refl _

theorem dictReaderLaw_proven : DictReaderLaw := by
  intro K O s
  refine ⟨s.events.length + ((nextLaw O s).2.names.getD []).length + 1, fun fuel hf => ?_⟩
  simp only [readerNext, bind_run, wr_line, wr_int, wr_eqInt, wr_truth, ite_run]
  unfold nextLaw at hf ⊢
  by_cases h0 : s.line = 0
  · simp only [h0, ↓reduceIte, wr_fieldnames, header_run, Int.ofNat_zero, beq_self_eq_true, bind_run] at hf ⊢
    rcases hh : headerLaw s with ⟨_ | e, s1⟩
    · simp only [hh] at hf ⊢
      have := header_events hh
      exact read_run O fuel s1 (by omega) (by omega)
    · exact ⟨s1.d, s1.it, rfl⟩
  · have h1 : ((s.line : Int) == 0) = false := by simp [h0]
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact read_run O fuel s (by omega) (by omega)

/-! ### `DictWriter` -/

section
variable (O : KOps K) (s : S K)

theorem w0_xa : (W0 O).getattr .self "extrasaction" s = (.ok (.str (if s.raises then "raise" else "ignore")), s) := rfl
theorem w0_eqStr (a b : String) : (W0 O).eq (.str a) (.str b) s = (.ok (.bool (a == b)), s) := rfl
theorem w0_str (a : String) : (W0 O).str a = .str a := rfl
theorem w0_truth (b : Bool) : (W0 O).truth (.bool b) s = (.ok b, s) := rfl
theorem w0_truthSet (l : List K) : (W0 O).truth (.set l) s = (.ok (!l.isEmpty), s) := rfl
theorem w0_keys : (W0 O).getattr .dict "keys" s = (.ok (.meth .dict "keys"), s) := rfl
theorem w0_getm : (W0 O).getattr .dict "get" s = (.ok (.meth .dict "get"), s) := rfl
theorem w0_callKeys : (W0 O).call (.meth .dict "keys") [] [] s = (.ok (.keys (s.d.map (·.1))), s) := rfl
theorem w0_callGet (k v : K) : (W0 O).call (.meth .dict "get") [.el k, .el v] [] s = match O.hashD k with
    | some e => (.error e, s)
    | none => (.ok (((get O s.d k).map cellV).getD (.el v)), s) := rfl
theorem w0_restval : (W0 O).getattr .self "restval" s = (.ok (.el s.restval), s) := rfl
theorem w0_sub (a b : List K) : (W0 O).sub (.keys a) (.row b) s = match firstErr O.hashS b with
    | some e => (.error e, s)
    | none => (.ok (.set (a.filter fun k => !b.any (O.eq k))), s) := by
  show (match firstErr O.hashS b with
    | some e => raise e
    | none => pure (.set (a.filter fun k => !b.any (O.eq k))) : M K (V K)) s = _
  cases firstErr O.hashS b <;> rfl
theorem w0_iterRow (l : List K) : (W0 O).iter (.row l) s = (.ok .it, { s with it := l }) := rfl
theorem w0_iterSet (l : List K) : (W0 O).iter (.set l) s = (.ok .it, { s with it := O.order l }) := rfl
theorem w0_repr (k : K) : (W0 O).repr (.el k) s = (O.repr k, s) := rfl
theorem w0_gen (a b c : V K) : (W0 O).newGen a b c s = (.gen, s) := rfl

end

theorem isStop_stop : isStop stop = true := rfl

/-- `[repr(x) for x in wrong]`. -/
theorem repr_run (O : KOps K) : ∀ (n : Nat) (acc : List String) (s : S K), s.it.length < n →
    ∃ it, reprAll (W0 O) .it n acc s =
      match reprsLaw O s.it with
      | .ok l => (.ok (acc ++ l), { s with it := it })
      | .error e => (.error e, { s with it := it })
  | n + 1, acc, s, h => by
    rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
    cases it with
    | nil =>
      refine ⟨[], ?_⟩
      simp only [reprAll, bind_run, tryE_run, w0_next, next0, w0_stop, isStop_stop, ↓reduceIte, pure_run, reprsLaw, List.append_nil]
    | cons k r =>
      cases hk : O.repr k with
      | error e =>
        refine ⟨r, ?_⟩
        simp only [reprAll, bind_run, tryE_run, w0_next, next0, pure_run, w0_repr, hk, reprsLaw]
      | ok t =>
        obtain ⟨it', ih⟩ := repr_run O n (acc ++ [t]) ⟨names, rk, rv, line, cur, events, raises, written, d, r⟩ (by simpa using h)
        refine ⟨it', ?_⟩
        simp only [reprAll, bind_run, tryE_run, w0_next, next0, pure_run, w0_repr, hk, reprsLaw, ih]
        cases reprsLaw O r <;> simp

theorem rowGen_run (O : KOps K) (s : S K) (names : List K) (hn : s.names = some names) (dd : V K) :
    rowGen (W0 O) .self dd s = (.ok .gen, { s with it := names }) := by
  rcases s with ⟨_, rk, rv, line, cur, events, raises, written, d, it⟩
  cases hn; rfl

/-- The names that `self.fieldnames - keys` looks at when the test fails: enough fuel for the message. -/
def wrongLen (O : KOps K) (names : List K) (d : List (K × Cell K)) : Nat :=
  (O.order ((d.map (·.1)).filter fun k => !names.any (O.eq k))).length

theorem check_run (O : KOps K) (n : Nat) (s : S K) (names : List K) (hn : s.names = some names) (hf : wrongLen O names s.d < n) :
    ∃ it, dictToList (W0 O) n .self .dict s =
      match checkLaw O s.raises names s.d with
      | some e => (.error e, { s with it := it })
      | none => (.ok .gen, { s with it := names }) := by
  rcases s with ⟨_, rk, rv, line, cur, events, raises, written, d, it⟩
  simp only at hn
  subst hn
  cases raises with
  | false =>
    refine ⟨it, ?_⟩
    simp only [dictToList, bind_run, w0_xa, w0_str, w0_eqStr, w0_truth, Bool.false_eq_true, ↓reduceIte, checkLaw, ite_run,
      show ("ignore" == "raise") = false from by decide]
    exact rowGen_run O _ names rfl _
  | true =>
    simp only [dictToList, bind_run, w0_xa, w0_str, w0_eqStr, w0_truth, ↓reduceIte, checkLaw, ite_run, beq_self_eq_true, w0_keys,
      w0_callKeys, w0_fieldnames, namesV, w0_sub]
    cases firstErr O.hashS names with
    | some e => exact ⟨it, rfl⟩
    | none =>
      simp only [w0_truthSet]
      unfold wrongLen at hf
      simp only at hf
      cases hw : ((d.map (·.1)).filter fun k => !names.any (O.eq k)).isEmpty with
      | true =>
        refine ⟨it, ?_⟩
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rowGen_run O _ names rfl _
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind_run, w0_iterSet]
        obtain ⟨it', h⟩ := repr_run O n [] ⟨some names, rk, rv, line, cur, events, true, written, d,
          O.order ((d.map (·.1)).filter fun k => !names.any (O.eq k))⟩ hf
        refine ⟨it', ?_⟩
        rw [h]
        cases reprsLaw O _ <;> rfl

theorem cellOf_cellV (c : Cell K) : cellOf (cellV c) = some c := by cases c <;> rfl

theorem getD_cell (o : Option (Cell K)) (v : K) : (o.map cellV).getD (.el v) = cellV (o.getD (.el v)) := by cases o <;> rfl

theorem pull_run (O : KOps K) : ∀ (n : Nat) (acc : List (Cell K)) (s : S K), s.it.length < n →
    ∃ it, pull O n acc s =
      match recordLaw O s.restval s.d s.it with
      | .ok l => (.ok .none, { s with it := it, written := s.written ++ [acc ++ l] })
      | .error e => (.error e, { s with it := it })
  | n + 1, acc, s, h => by
    rcases s with ⟨names, rk, rv, line, cur, events, raises, written, d, it⟩
    cases it with
    | nil =>
      refine ⟨[], ?_⟩
      simp only [pull, genStep, bind_run, tryE_run, w0_next, next0, w0_stop, isStop_stop, ↓reduceIte, pure_run, recordLaw,
        List.append_nil]
    | cons k r =>
      cases hk : O.hashD k with
      | some e =>
        refine ⟨r, ?_⟩
        simp only [pull, genStep, bind_run, tryE_run, w0_next, next0, pure_run, recordLaw, hk, w0_getm, w0_restval, w0_callGet,
          genErr, w0_stop, inGen]
        rfl
      | none =>
        simp only [pull, genStep, bind_run, tryE_run, w0_next, next0, pure_run, recordLaw, hk, w0_getm, w0_restval, w0_callGet,
          getD_cell, cellOf_cellV]
        cases ht : cellText O ((get O d k).getD (.el rv)) with
        | some e => exact ⟨r, rfl⟩
        | none =>
          obtain ⟨it', ih⟩ := pull_run O n (acc ++ [(get O d k).getD (.el rv)])
            ⟨names, rk, rv, line, cur, events, raises, written, d, r⟩ (by simpa using h)
          refine ⟨it', ?_⟩
          simp only [ih]
          cases recordLaw O rv d r <;> simp

/-- `r` is the end of a write with this exception, or with `None`, after which these rows have been written. -/
def Writes (r : Py (V K) × S K) (s : S K) (rows : List (List (Cell K))) (e : Option PyExc) : Prop :=
  r.1 = (match e with | some e => .error e | none => .ok .none) ∧ r.2.written = s.written ++ rows

theorem w1_steps (O : KOps K) (fuel : Nat) (s : S K) : writerow (W1 O fuel) .self .dict s =
    (dictToList (W0 O) fuel .self .dict >>= fun row => (W1 O fuel).call (.meth .wr "writerow") [row] []) s := rfl

theorem row_writes (O : KOps K) (fuel : Nat) (s : S K) (names : List K) (hn : s.names = some names)
    (hf : wrongLen O names s.d < fuel) : Writes (writerow (W1 O fuel) .self .dict s) s
      (match rowLaw O s.raises names s.restval s.d with | .ok l => [l] | .error _ => [])
      (match rowLaw O s.raises names s.restval s.d with | .ok _ => none | .error e => some e) := by
  rw [w1_steps, bind_run]
  obtain ⟨it, h⟩ := check_run O fuel s names hn hf
  rw [h, rowLaw]
  cases checkLaw O s.raises names s.d with
  | some e => exact ⟨rfl, (List.append_nil _).symm⟩
  | none =>
    show Writes (pullAll O { s with it := names }) s _ _
    obtain ⟨it', h'⟩ := pull_run O (names.length + 1) [] { s with it := names } (Nat.lt_succ_self _)
    unfold pullAll
    rw [h']
    cases recordLaw O s.restval s.d names with
    | error e => exact ⟨rfl, (List.append_nil _).symm⟩
    | ok l => exact ⟨rfl, rfl⟩

/-- `DictWriter.writerow(d)` over a list of names: it writes one row, or raises and writes nothing; `rowLaw` says which. -/
def DictWriterowLaw : Prop := ∀ (K : Type) (O : KOps K) (s : S K) (names : List K), s.names = some names →
  ∃ N, ∀ fuel ≥ N, Writes (writerow (W1 O fuel) .self .dict s) s
    (match rowLaw O s.raises names s.restval s.d with | .ok l => [l] | .error _ => [])
    (match rowLaw O s.raises names s.restval s.d with | .ok _ => none | .error e => some e)

theorem dictWriterowLaw_proven : DictWriterowLaw := fun _ O s names hn =>
  ⟨wrongLen O names s.d + 1, fun fuel hf => row_writes O fuel s names hn (by omega)⟩

theorem w1_rows (O : KOps K) (fuel : Nat) (s : S K) (l : List (Py (List (K × Cell K)))) :
    writerows (W1 O fuel) .self (.dicts l) s = pullRows O fuel l s := rfl

theorem rows_writes (O : KOps K) (fuel : Nat) (names : List K) : ∀ (l : List (Py (List (K × Cell K)))) (s : S K),
    s.names = some names → (∀ d, .ok d ∈ l → wrongLen O names d < fuel) →
    Writes (pullRows O fuel l s) s (rowsLaw O s.raises names s.restval l).1 (rowsLaw O s.raises names s.restval l).2
  | [], s, _, _ => ⟨rfl, (List.append_nil _).symm⟩
  | .error e :: r, s, _, _ => by
    simp only [pullRows, rowsLaw, ite_run]
    cases isStop e <;> exact ⟨rfl, (List.append_nil _).symm⟩
  | .ok d :: r, s, hn, hf => by
    simp only [pullRows, rowsLaw]
    obtain ⟨it, h⟩ := check_run O fuel { s with d := d } names hn (hf d (by simp))
    simp only [bind_run, tryE_run, h]
    cases checkLaw O s.raises names d with
    | some e =>
      simp only
      cases isStop e <;> exact ⟨rfl, (List.append_nil _).symm⟩
    | none =>
      simp only [pure_run, ↓reduceIte, bind_run, pullAll]
      obtain ⟨it', h'⟩ := pull_run O (names.length + 1) [] { s with d := d, it := names } (Nat.lt_succ_self _)
      simp only [h']
      cases recordLaw O s.restval d names with
      | error e => exact ⟨rfl, (List.append_nil _).symm⟩
      | ok row =>
        have ih := rows_writes O fuel names r { s with d := d, it := it', written := s.written ++ [[] ++ row] } hn
          fun d hd => hf d (List.mem_cons_of_mem _ hd)
        exact ⟨ih.1, by rw [ih.2]; simp⟩

/-- `DictWriter.writerows(l)` over a list of names, for an iterable of dicts that may raise: `rowsLaw` gives the rows written and
the exception. So each dict is tested, made a row and written before the next one is asked for. -/
def DictWriterowsLaw : Prop := ∀ (K : Type) (O : KOps K) (s : S K) (names : List K) (l : List (Py (List (K × Cell K)))),
  s.names = some names → ∃ N, ∀ fuel ≥ N, Writes (writerows (W1 O fuel) .self (.dicts l) s) s
    (rowsLaw O s.raises names s.restval l).1 (rowsLaw O s.raises names s.restval l).2

theorem dictWriterowsLaw_proven : DictWriterowsLaw := by
  intro K O s names l hn
  have : ∀ l : List (Py (List (K × Cell K))), ∃ N, ∀ d, .ok d ∈ l → wrongLen O names d < N := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons a r ih =>
      obtain ⟨N, h⟩ := ih
      cases a with
      | error e => exact ⟨N, fun d hd => h d (by simpa using hd)⟩
      | ok a =>
        refine ⟨N + wrongLen O names a + 1, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with hd | hd
        · cases hd; omega
        · have := h d hd; omega
  obtain ⟨N, h⟩ := this l
  exact ⟨N, fun fuel hf => rows_writes O fuel names l s hn fun d hd => Nat.lt_of_lt_of_le (h d hd) hf⟩

/-- `dict(zip(self.fieldnames, self.fieldnames))`. -/
def headerPairs (names : List K) : List (K × Cell K) := names.map fun k => (k, .el k)

section
variable (O : KOps K) (n : Nat) (s : S K)
theorem w2_fieldnames : (W2 O n).getattr .self "fieldnames" s = (.ok (namesV s), s) := rfl
theorem w2_glob (g : String) : (W2 O n).glob g = .glob g := rfl
theorem w2_zip (a b : List K) : (W2 O n).call (.glob "zip") [.row a, .row b] [] s = (.ok (.zip a b), s) := rfl
theorem w2_dict (a b : List K) : (W2 O n).call (.glob "dict") [.zip a b] [] s =
    match assign O [] ((a.zip b).map fun p => (p.1, .el p.2)) with
    | .ok d => (.ok .dict, { s with d := d })
    | .error e => (.error e, s) := rfl
end

theorem header_steps (O : KOps K) (fuel : Nat) (s : S K) (names : List K) (hn : s.names = some names) :
    writeheader (W2 O fuel) .self s = match assign O [] (headerPairs names) with
      | .ok d => writerow (W1 O fuel) .self .dict { s with d := d }
      | .error e => (.error e, s) := by
  rcases s with ⟨_, rk, rv, line, cur, events, raises, written, d, it⟩
  simp only at hn
  subst hn
  have hz : (names.zip names).map (fun p => (p.1, Cell.el p.2)) = headerPairs names := by
    unfold headerPairs
    induction names <;> simp_all
  simp only [writeheader, bind_run, w2_fieldnames, namesV, w2_glob, w2_zip, w2_dict, hz]
  cases assign O [] (headerPairs names) <;> rfl

/-- `writeheader` over a list of names: an unhashable name raises and nothing is written; otherwise the outcome is that of
`writerow` on the dict of each name to itself. When nothing raises, that is one row with, for each name, the last of the
names equal to it: `[1, True]` writes `True` twice. -/
def DictWriteheaderLaw : Prop := ∀ (K : Type) (O : KOps K) (s : S K) (names : List K), O.Equiv → s.names = some names →
  ∃ N, ∀ fuel ≥ N, let r := writeheader (W2 O fuel) .self s
    match firstErr O.hashD names with
    | some e => Writes r s [] (some e)
    | none => ∃ d, assign O [] (headerPairs names) = .ok d ∧
      Writes r s (match rowLaw O s.raises names s.restval d with | .ok l => [l] | .error _ => [])
        (match rowLaw O s.raises names s.restval d with | .ok _ => none | .error e => some e) ∧
      (firstErr O.hashS names = none → firstErr O.text names = none →
        Writes r s [names.map fun k => (lastOf O (headerPairs names) k).getD (.el k)] none)

theorem firsts_mem (O : KOps K) (P : K → Prop) : ∀ (l : List (K × Cell K)) (ks : List K), (∀ k ∈ ks, P k) → (∀ p ∈ l, P p.1) →
    ∀ k ∈ l.foldl (fun ks p => if ks.any (O.eq · p.1) then ks else ks ++ [p.1]) ks, P k
  | [], _, h, _ => h
  | p :: r, ks, h, hl => by
    refine firsts_mem O P r _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    dsimp only
    split
    · exact h
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h k hk
      · rw [List.mem_singleton.1 hk]; exact hl p (by simp)

theorem firstErr_mem {f : K → Option PyExc} : ∀ {l : List K}, firstErr f l = none → ∀ k ∈ l, f k = none
  | a :: r, h, k, hk => by
    simp only [firstErr] at h
    cases ha : f a with
    | some e => simp [ha] at h
    | none =>
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ha
      · exact firstErr_mem (by simpa [ha] using h) k hk

/-- The last equal name is one of the names, and there is one. -/
theorem last_mem (O : KOps K) (k : K) (P : Cell K → Prop) : ∀ (l : List (K × Cell K)) (r : Option (Cell K)),
    (∀ p ∈ l, P p.2) → (∀ c, r = some c → P c) →
    (∀ c, l.foldl (fun r p => if O.eq p.1 k then some p.2 else r) r = some c → P c)
  | [], _, _, h => h
  | p :: t, r, hl, h => by
    refine last_mem O k P t _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_
    dsimp only
    split
    · intro c hc; cases hc; exact hl p (by simp)
    · exact h

theorem last_some (O : KOps K) (k : K) : ∀ (l : List (K × Cell K)) (r : Option (Cell K)),
    (r.isSome ∨ ∃ p ∈ l, O.eq p.1 k = true) → (l.foldl (fun r p => if O.eq p.1 k then some p.2 else r) r).isSome
  | [], _, h => by rcases h with h | ⟨_, h, _⟩; exact h; exact nomatch h
  | p :: t, r, h => by
    refine last_some O k t _ ?_
    by_cases hp : O.eq p.1 k = true
    · exact .inl (by simp [hp])
    · rcases h with h | ⟨q, hq, he⟩
      · exact .inl (by simp [hp, h])
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd he hp
        · exact .inr ⟨q, hq, he⟩

theorem record_ok (O : KOps K) (rv : K) (d : List (K × Cell K)) (g : K → Cell K) : ∀ l : List K,
    (∀ k ∈ l, O.hashD k = none ∧ (get O d k).getD (.el rv) = g k ∧ cellText O (g k) = none) → recordLaw O rv d l = .ok (l.map g)
  | [], _ => rfl
  | k :: r, h => by
    obtain ⟨h1, h2, h3⟩ := h k (by simp)
    simp only [recordLaw, h1, h2, h3, record_ok O rv d g r fun k hk => h k (List.mem_cons_of_mem _ hk), List.map_cons]

theorem dictWriteheaderLaw_proven : DictWriteheaderLaw := by
  intro K O s names hO hn
  have hk : (headerPairs names).map (·.1) = names := by simp [headerPairs, Function.comp_def]
  have ha := assign_is hO (headerPairs names)
  rw [hk] at ha
  cases hd : firstErr O.hashD names with
  | some e =>
    rw [hd] at ha
    exact ⟨0, fun fuel _ => by dsimp only; rw [header_steps O fuel s names hn, ha]; exact ⟨rfl, (List.append_nil _).symm⟩⟩
  | none =>
    rw [hd] at ha
    obtain ⟨d, h1, h2, h3⟩ := ha
    refine ⟨wrongLen O names d + 1, fun fuel hf => ⟨d, h1, ?_⟩⟩
    rw [header_steps O fuel s names hn, h1]
    have hw := row_writes O fuel { s with d := d } names hn (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hf)
    refine ⟨hw, fun hs ht => ?_⟩
    have hm : ∀ k ∈ d.map (·.1), k ∈ names := by
      rw [h3]
      refine firsts_mem O (· ∈ names) _ _ (fun _ h => nomatch h) fun p hp => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact hk
    have hc : checkLaw O s.raises names d = none := by
      have : ((d.map (·.1)).filter fun k => !names.any (O.eq k)) = [] := by
        refine List.filter_eq_nil_iff.2 fun k hk => ?_
        have : names.any (O.eq k) = true := List.any_eq_true.2 ⟨k, hm k hk, hO.1 k⟩
        simp [this]
      unfold checkLaw
      cases s.raises
      · rfl
      · simp only [hs, this, ↓reduceIte, List.isEmpty_nil]
    have hr : recordLaw O s.restval d names = .ok (names.map fun k => (lastOf O (headerPairs names) k).getD (.el k)) := by
      refine record_ok O _ d _ names fun k hk => ⟨firstErr_mem hd k hk, ?_, ?_⟩
      · rw [h2]
        have : (lastOf O (headerPairs names) k).isSome := last_some O k _ _
          (.inr ⟨(k, .el k), List.mem_map.2 ⟨k, hk, rfl⟩, hO.1 k⟩)
        cases h : lastOf O (headerPairs names) k with
        | none => simp [h] at this
        | some c => rfl
      · have hP := last_mem O k (fun c => cellText O c = none) (headerPairs names) none
          (fun p hp => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp; exact firstErr_mem ht k hk) (fun _ h => nomatch h)
        cases h : lastOf O (headerPairs names) k with
        | none => exact firstErr_mem ht k hk
        | some c => exact hP c h
    have : rowLaw O s.raises names s.restval d = .ok (names.map fun k => (lastOf O (headerPairs names) k).getD (.el k)) := by
      rw [rowLaw, hc]; exact hr
    have hw' := hw
    simp only [this] at hw'
    exact hw'

end PyLean.TextLibs.Csv.Obj.Real
