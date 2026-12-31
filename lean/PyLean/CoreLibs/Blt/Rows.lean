import PyLean.CoreLibs.Blt.Tame

/-! Python/bltinmodule.c, CPython 3.15.2: the laws of the entries, each of a function that is put in the place of the model, and their proofs -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

def QuantLaw (f g : ∀ {O E S : Type}, World O E S → O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (x : O) (s : S) (y : Res E S O), (AllAt W x s y ↔ Gives (f W x) s y) ∧ (AnyAt W x s y ↔ Gives (g W x) s y)
theorem quantLaw : QuantLaw @builtinAll @builtinAny := fun _ _ _ _ _ _ _ => ⟨all_iff, any_iff⟩
def FilterNewLaw (f : ∀ {O E S : Type}, World O E S → Bool → List O → Option (List (String × O)) → L E S (FilterO O)) (g : ∀ {O E S : Type}, World O E S → List O → Option (List (String × O)) → L E S (FilterO O)) : Prop :=
  ∀ (O E S : Type) (W : World O E S) args kw (s : S) (y : Res E S (FilterO O)), (∀ own, FilterNewAt W own args kw s y ↔ Gives (f W own args kw) s y) ∧ (FilterNewAt W false args kw s y ↔ Gives (g W args kw) s y)
theorem filterNewLaw : FilterNewLaw @filterNew @filterVectorcall := fun _ _ _ _ _ _ _ _ => ⟨fun _ => filterNew_iff, filterVectorcall_iff⟩
def FilterNextLaw (f : ∀ {O E S : Type} [DecidableEq O], World O E S → FilterO O → L E S (Option O)) : Prop := ∀ (O E S : Type) [DecidableEq O] (W : World O E S) lz (s : S) y, FilterNextAt W lz s y ↔ Gives (f W lz) s y
theorem filterNextLaw : FilterNextLaw @filterNext := fun _ _ _ _ _ _ _ _ => filterNext_iff
/-- aiter() is the slot am_aiter with the checks of PyObject_GetAIter(), anext() the slot am_anext. -/
def AnextLaw (f : ∀ {O E S : Type}, World O E S → O → L E S O) (g : ∀ {O E S : Type}, World O E S → O → Option O → L E S (Made O)) : Prop :=
  ∀ (O E S : Type) (W : World O E S) a (s : S), (∀ y, Ask (W.aiter a s) y (fun r s => y = (.ok r, s)) ↔ Gives (f W a) s y) ∧ ∀ d y, AnextAt W a d s y ↔ Gives (g W a d) s y
theorem anextLaw : AnextLaw @builtinAiter @builtinAnext := fun _ _ _ _ _ _ => ⟨fun _ => ask_last, fun _ _ => anext_iff⟩
def MapNewLaw (f g : ∀ {O E S : Type}, World O E S → List O → Option (List (String × O)) → L E S (MapO O)) : Prop :=
  ∀ (O E S : Type) (W : World O E S) args kw (s : S) y, (MapNewAt W args kw s y ↔ Gives (f W args kw) s y) ∧ (MapNewAt W args kw s y ↔ Gives (g W args kw) s y)
theorem mapNewLaw : MapNewLaw @mapNew @mapVectorcall := fun _ _ _ _ _ _ _ _ => ⟨mapNew_iff, mapVectorcall_iff⟩
def MapNextLaw (f : ∀ {O E S : Type}, World O E S → MapO O → L E S (Option O)) : Prop := ∀ (O E S : Type) (W : World O E S) lz (s : S) y, MapNextAt W lz s y ↔ Gives (f W lz) s y
theorem mapNextLaw : MapNextLaw @mapNext := fun _ _ _ _ _ _ _ => mapNext_iff
def ZipNewLaw (f : ∀ {O E S : Type}, World O E S → Tuples O S → List O → Option (List (String × O)) → L E S (ZipO O)) : Prop := ∀ (O E S : Type) (W : World O E S) T args kw (s : S) y, ZipNewAt W T args kw s y ↔ Gives (f W T args kw) s y
theorem zipNewLaw : ZipNewLaw @zipNew := fun _ _ _ _ _ _ _ _ _ => zipNew_iff
def ZipNextLaw (f : ∀ {O E S : Type}, World O E S → Tuples O S → ZipO O → L E S (Option Nat)) : Prop := ∀ (O E S : Type) (W : World O E S) T lz (s : S) y, ZipNextAt W T lz s y ↔ Gives (f W T lz) s y
theorem zipNextLaw : ZipNextLaw @zipNext := fun _ _ _ _ _ _ _ _ => zipNext_iff

/-- PyTuple_New(), PyTuple_SET_ITEM(), Py_INCREF() and Py_DECREF() as they work: a new tuple is none of the live ones, storing changes one place of one tuple, and the counts are no members. -/
structure Sound (T : Tuples O S) (live : Nat → S → Prop) : Prop where
  fresh : ∀ n s u, live u s → (T.new n s).1 ≠ u
  size : ∀ n s, (T.get (T.new n s).1 (T.new n s).2).length = n
  others : ∀ n s u, u ≠ (T.new n s).1 → T.get u (T.new n s).2 = T.get u s
  put : ∀ t i x s, T.get t (T.set t i x s) = (T.get t s).set i x
  apart : ∀ t i x s u, u ≠ t → T.get u (T.set t i x s) = T.get u s
  held : ∀ t s u, T.get u (T.hold t s) = T.get u s
/-- When each iterator has an item: the answer holds these items in the order of the iterators. It is the tuple of the zip object when nobody else has that, and else a new one. No other live tuple changes, and that of the zip object only when nobody else has it:
so nobody can tell from the members of a tuple that it is used again. -/
def ZipTuple (f : ∀ {O E S : Type}, World O E S → Tuples O S → ZipO O → L E S (Option Nat)) : Prop := ∀ (O E S : Type) (W : World O E S) (T : Tuples O S) (live : Nat → S → Prop) (item : O → O) lz (s : S), Sound T live →
  (∀ it ∈ lz.ittuple, ∀ s, ∃ s', W.next it s = (.ok (some (item it)), s') ∧ ∀ u, T.get u s' = T.get u s) → lz.ittuple ≠ [] → live lz.result s → (T.get lz.result s).length = lz.ittuple.length →
  ∃ t s', Gives (f W T lz) s (.ok (some t), s') ∧ T.get t s' = lz.ittuple.map item ∧ (T.shared lz.result s = false → t = lz.result) ∧ (T.shared lz.result s = true → ¬live t s) ∧
    ∀ u, live u s → (u = lz.result → T.shared lz.result s = true) → T.get u s' = T.get u s
theorem fill_tame {W : World O E S} {T : Tuples O S} {live} (H : Sound T live) {item : O → O} {t} : ∀ {l : List O} {i s}, (∀ it ∈ l, ∀ s, ∃ s', W.next it s = (.ok (some (item it)), s') ∧ ∀ u, T.get u s' = T.get u s) → (T.get t s).length = i + l.length →
    ∃ s', (∀ N (K : S → Prop), K s' → FillAt W T t N K l i s) ∧ T.get t s' = (T.get t s).take i ++ l.map item ∧ ∀ u, u ≠ t → T.get u s' = T.get u s
  | [], i, s, _, h => ⟨s, fun _ _ k => k, by simp only [List.length_nil, Nat.add_zero] at h; rw [← h]; simp, fun _ _ => rfl⟩
  | it :: l, i, s, q, h => by
    obtain ⟨s1, n, g⟩ := q it (by simp) s
    simp only [List.length_cons] at h
    obtain ⟨s2, a, b, c⟩ := fill_tame H (t := t) (l := l) (i := i + 1) (s := T.set t i (item it) s1) (fun x hx => q x (by simp [hx])) (by rw [H.put, List.length_set, g]; omega)
    refine ⟨s2, fun N K k => ?_, ?_, fun u hu => by rw [c u hu, H.apart _ _ _ _ _ hu, g]⟩
    · unfold FillAt; rw [n]; exact ⟨nofun, fun _ e => by cases e; exact a N K k⟩
    · rw [b, H.put, g, List.take_succ_eq_append_getElem (by rw [List.length_set]; omega), List.getElem_set_self, List.take_set_of_le (Nat.le_refl i)]; simp
theorem zipTuple : ZipTuple @zipNext := fun _ _ _ W T live item lz s H q n lv len => by
  cases sh : T.shared lz.result s with
  | false =>
    obtain ⟨s', a, b, c⟩ := fill_tame H (t := lz.result) (i := 0) (s := T.hold lz.result s) q (by rw [H.held, len]; omega)
    exact ⟨lz.result, s', zipNext_iff.1 ⟨fun e => absurd e n, fun _ => ⟨fun _ => a _ _ rfl, fun e => by rw [sh] at e; cases e⟩⟩, by simpa using b, fun _ => rfl, nofun, fun u _ hu => by
      rw [c u fun e => (by cases hu e), H.held]⟩
  | true =>
    have fr := H.fresh lz.ittuple.length s
    obtain ⟨s', a, b, c⟩ := fill_tame H (t := (T.new lz.ittuple.length s).1) (i := 0) (s := (T.new lz.ittuple.length s).2) q (by rw [H.size]; omega)
    exact ⟨(T.new lz.ittuple.length s).1, s', zipNext_iff.1 ⟨fun e => absurd e n, fun _ => ⟨fun e => (by rw [sh] at e; cases e), fun _ => a _ _ rfl⟩⟩, by simpa using b, nofun, fun _ l => fr _ l rfl, fun u lu _ => by
      rw [c u fun e => fr u lu e.symm, H.others _ _ _ fun e => fr u lu e.symm]⟩

/-- What __reduce__() gives: the type; for filter a new tuple of function and iterator, for map a new tuple of the function and all iterators, for zip its own tuple of iterators; and True as the state only of a strict object. -/
def ReduceLaw (f : ∀ {O E S : Type}, World O E S → O → FilterO O → Reduced O) (g : ∀ {O E S : Type}, World O E S → O → MapO O → Reduced O) (h : ∀ {O E S : Type}, World O E S → O → ZipO O → Reduced O) : Prop :=
  ∀ (O E S : Type) (W : World O E S) ty, (∀ a b, f W ty ⟨a, b⟩ = ⟨ty, .fresh [a, b], none⟩) ∧
    (∀ a l, g W ty ⟨a, l, false⟩ = ⟨ty, .fresh (a :: l), none⟩ ∧ g W ty ⟨a, l, true⟩ = ⟨ty, .fresh (a :: l), some (W.ofBool true)⟩) ∧
    ∀ l r, h W ty ⟨l, r, false⟩ = ⟨ty, .own l, none⟩ ∧ h W ty ⟨l, r, true⟩ = ⟨ty, .own l, some (W.ofBool true)⟩
theorem copy_all (l d : List O) : copyArgs l d = d ++ l := by
  have h : ∀ n, n ≤ l.length → (List.range n).foldl (fun a i => match l[i]? with | some it => a ++ [it] | none => a) d = d ++ l.take n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro hn; rw [List.range_succ, List.foldl_append, ih (by omega)]; simp only [List.foldl_cons, List.foldl_nil]; rw [List.getElem?_eq_getElem (by omega), List.take_succ_eq_append_getElem (by omega)]; exact List.append_assoc _ _ _
  exact (h _ (Nat.le_refl _)).trans (by rw [List.take_length])
theorem reduceLaw : ReduceLaw @filterReduce @mapReduce @zipReduce := fun _ _ _ W ty => ⟨fun _ _ => rfl, fun a l => ⟨by unfold mapReduce; dsimp only; rw [copy_all]; rfl, by unfold mapReduce; dsimp only; rw [copy_all]; rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
/-- What an object is asked to be: the truth of the state, asked once. The answer is None; an exception of `__bool__` comes out, and the object stays as it was. -/
def SetstateLaw (f : ∀ {O E S : Type}, World O E S → MapO O → O → L E S (Except E O × MapO O)) (g : ∀ {O E S : Type}, World O E S → ZipO O → O → L E S (Except E O × ZipO O)) : Prop :=
  ∀ (O E S : Type) (W : World O E S) x (s : S), (∀ lz y, Try (W.truth x s) (fun e s => y = (.ok (.error e, lz), s)) (fun b s => y = (.ok (.ok W.none, ⟨lz.func, lz.iters, b⟩), s)) ↔ Gives (f W lz x) s y) ∧
    ∀ lz y, Try (W.truth x s) (fun e s => y = (.ok (.error e, lz), s)) (fun b s => y = (.ok (.ok W.none, ⟨lz.ittuple, lz.result, b⟩), s)) ↔ Gives (g W lz x) s y
theorem setstateLaw : SetstateLaw @mapSetstate @zipSetstate := fun _ _ _ W x s => ⟨fun lz y => by unfold mapSetstate; bl, fun lz y => by unfold zipSetstate; bl⟩
def MinMaxLaw (f g : ∀ {O E S : Type} [DecidableEq O], World O E S → List O → Option (List (String × O)) → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (W : World O E S) args kw (s : S) y,
  (MinMaxAt W "min" W.lt args kw s y ↔ Gives (f W args kw) s y) ∧ (MinMaxAt W "max" W.gt args kw s y ↔ Gives (g W args kw) s y)
theorem minMaxLaw : MinMaxLaw @builtinMin @builtinMax := fun _ _ _ _ _ _ _ _ _ => ⟨minMax_iff (less := true), minMax_iff (less := false)⟩
def SortedLaw (f : ∀ {O E S : Type}, World O E S → List O → Option (List (String × O)) → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) args kw (s : S) y, SortedAt W args kw s y ↔ Gives (f W args kw) s y
theorem sortedLaw : SortedLaw @builtinSorted := fun _ _ _ _ _ _ _ _ => sorted_iff
/-- The answer was not there before the call. -/
def SortedNew (f : ∀ {O E S : Type}, World O E S → List O → Option (List (String × O)) → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (there : S → O → Prop) args kw (s : S) r s', NewLists W there → Gives (f W args kw) s (.ok r, s') → ¬there s r
theorem sortedNew : SortedNew @builtinSorted := fun _ _ _ _ _ _ _ _ _ _ => sorted_new
def SumLaw (f : ∀ {O E S : Type}, World O E S → O → Option O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) x start (s : S) y, SumAt W x start s y ↔ Gives (f W x start) s y
theorem sumLaw : SumLaw @builtinSum := fun _ _ _ _ _ _ _ _ => sum_iff

/-! ### What the entries state -/
def QuantLaws : Prop := QuantLaw @builtinAll @builtinAny ∧ QuantClosed @builtinAll @builtinAny
theorem quantLaws : QuantLaws := ⟨quantLaw, quantClosed⟩
def FilterLaws : Prop := FilterNewLaw @filterNew @filterVectorcall ∧ FilterNextLaw @filterNext
theorem filterLaws : FilterLaws := ⟨filterNewLaw, filterNextLaw⟩
def NextLaws : Prop := NextLaw @builtinNext ∧ IterLaw @builtinIter ∧ AnextLaw @builtinAiter @builtinAnext
theorem nextLaws : NextLaws := ⟨nextLaw, iterLaw, anextLaw⟩
def MapLaws : Prop := MapNewLaw @mapNew @mapVectorcall ∧ MapNextLaw @mapNext
theorem mapLaws : MapLaws := ⟨mapNewLaw, mapNextLaw⟩
def ZipLaws : Prop := ZipNewLaw @zipNew ∧ ZipNextLaw @zipNext ∧ ZipTuple @zipNext
theorem zipLaws : ZipLaws := ⟨zipNewLaw, zipNextLaw, zipTuple⟩
def StateLaws : Prop := ReduceLaw @filterReduce @mapReduce @zipReduce ∧ SetstateLaw @mapSetstate @zipSetstate
theorem stateLaws : StateLaws := ⟨reduceLaw, setstateLaw⟩
def MinMaxLaws : Prop := MinMaxLaw @builtinMin @builtinMax ∧ MinMaxClosed @builtinMin @builtinMax
theorem minMaxLaws : MinMaxLaws := ⟨minMaxLaw, minMaxClosed⟩
def SortLaws : Prop := SortedLaw @builtinSorted ∧ SortedNew @builtinSorted
theorem sortLaws : SortLaws := ⟨sortedLaw, sortedNew⟩
def SumLaws : Prop := SumLaw @builtinSum ∧ SumInts @builtinSum ∧ SumFloats @builtinSum
theorem sumLaws : SumLaws := ⟨sumLaw, sumInts, sumFloats⟩
def CsLaws : Prop := CsLaw csFromDouble csAdd csToDouble
theorem csLaws : CsLaws := csLaw
end PyLean.CoreLibs.Blt
