import PyLean.TextLibs.CsvHasHeader

/-!
`Sniffer.has_header` in terms of its columns, `Lib/csv.py:466-527`.

`HasHeaderSpec` says what `has_header` returns without its dict and loops: the header is the first
row; up to 22 more rows are fetched and the first 21 of them are the sample, of which the rows as
wide as the header count; a column counts if all its cells there have one type (`complex` when
`complex()` accepts the cell, else its length); and each counting column votes on the header cell.
A `None` cell in a column that still counts raises `TypeError`, before any later reader error.
-/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs PyLean.LongObj.Cplx

set_option linter.unusedSimpArgs false

/-- Does `complex(s)` accept the text `s`: the parser of `Objects/complexobject.c:950-1101`. -/
def complexAccepts (db : UniDB) (s : List Nat) : Bool :=
  match complex_from_str db Dbl.asciiStrtod s "" with
  | .ok _ => true
  | .error _ => false

/-- The type a data cell gives the column: `complex` if `complex()` takes it, else its length.
`none` for a `None` cell, on which `complex()` raises `TypeError`. -/
def cellSpec (db : UniDB) : Field → Option ColType
  | .str s => some (if complexAccepts db s then .cplx else .len s.length)
  | .float _ => some .cplx
  | .none => none

/-- `row[col]`, for a row as wide as the header. -/
def cellAt (r : List Field) (col : Nat) : Field := r.getD col .none

/-- The types of the cells of column `col` in the rows `A`. -/
def cellsOf (db : UniDB) (A : List (List Field)) (col : Nat) : List (Option ColType) :=
  A.map fun r => cellSpec db (cellAt r col)

/-- All the same, and none from a `None` cell. -/
def uniform : List (Option ColType) → Bool
  | [] => true
  | x :: r => x.isSome && r.all (· == x)

/-- The type the cells of a column agree on; `None` with no rows. -/
def agreed (db : UniDB) (A : List (List Field)) (col : Nat) : ColType :=
  match A with
  | [] => .unset
  | r :: _ => (cellSpec db (cellAt r col)).getD .unset

/-- Row `r`, after the rows `A`, has a `None` cell in a column whose cells in `A` agree. -/
def rowHit (db : UniDB) (columns : Nat) (A : List (List Field)) (r : List Field) : Bool :=
  (List.range columns).any fun col => cellAt r col == .none && uniform (cellsOf db A col)

/-- Some row has a `None` cell in a column whose cells in the rows before it agree. -/
def hitFrom (db : UniDB) (columns : Nat) : List (List Field) → List (List Field) → Bool
  | _, [] => false
  | A, r :: B => rowHit db columns A r || hitFrom db columns (A ++ [r]) B

/-- The vote of one column on the header cell `h`: `+1` for a header. -/
def voteCol (db : UniDB) (h : Field) : ColType → Py Int
  | .len n =>
    match h with
    | .str s => .ok (if s.length ≠ n then 1 else -1)
    | .float _ => .error (.typeError "object of type 'float' has no len()")
    | .none => .error (.typeError "object of type 'NoneType' has no len()")
  | .cplx =>
    match h with
    | .str s => .ok (if complexAccepts db s then -1 else 1)
    | .float _ => .ok (-1)
    | .none => .ok 1
  | .unset => .ok 1

/-- `next(rdr)` up to `n` times: the rows, and the exception if a call raised. -/
def readRows (d : Dialect) (fuel : Nat) : Nat → RCtx → List (List Field) × Option PyExc
  | 0, _ => ([], Option.none)
  | n + 1, c =>
    match readerNext d fuel c with
    | (_, .error e) => ([], some e)
    | (_, .ok Option.none) => ([], Option.none)
    | (c', .ok (some row)) =>
      let r := readRows d fuel n c'
      (row :: r.1, r.2)

def noneErr : PyExc := .typeError "complex() argument must be a string or a number, not NoneType"

/-- `has_header` for every sample, every result of `self.sniff`, every registry and field limit:
what `self.sniff` and `reader` raise comes out; an empty reader is `StopIteration`; then the vote
over the columns, as described at the top. -/
def HasHeaderSpec : Prop :=
  ∀ (db : UniDB) (reg : Registry) (limit : Int) (fuel : Nat) (sample : List Nat) (sniffed : Py Obj),
    hasHeader db reg limit fuel sample sniffed =
      match sniffed with
      | .error e => .error e
      | .ok o =>
        match csvReader reg limit ⟨[iterObj (ioSteps sample), o], []⟩ with
        | .error e => .error e
        | .ok (d, c) =>
          match readerNext d fuel c with
          | (_, .error e) => .error e
          | (_, .ok Option.none) => .error .stopIteration
          | (c, .ok (some header)) =>
            let rows := readRows d fuel 22 c
            let regs := (rows.1.take 21).filter (·.length == header.length)
            if hitFrom db header.length [] regs then .error noneErr
            else
              match rows.2 with
              | some e => .error e
              | Option.none =>
                (((List.range header.length).filter fun col => uniform (cellsOf db regs col)).mapM
                  fun col => voteCol db (cellAt header col) (agreed db regs col)).map
                  fun l => decide (l.sum > 0)

/-! ### Cells -/

theorem inner_err {sd : Strtod Dbl} {s : List Nat} {len : Nat} {e : PyExc}
    (h : complex_from_string_inner sd s len = .error e) : e = malformed := by
  unfold complex_from_string_inner at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp only [bne_iff_ne, ne_eq, ite_not] at h; split at h <;> first | (cases h; rfl) | simp_all)
    | simp_all

theorem complex_from_str_err {db : UniDB} {s : List Nat} {r : String} {e : PyExc}
    (h : complex_from_str db Dbl.asciiStrtod s r = .error e) : ∃ m, e = .valueError m := by
  simp only [complex_from_str, withUnderscores] at h
  repeat' split at h
  all_goals first
    | exact ⟨_, (inner_err h)⟩
    | (cases h; exact ⟨_, rfl⟩)
    | simp_all

/-- `complex(s)` on a text: it takes it, or raises `ValueError`. -/
theorem complexOf_str (db : UniDB) (s : List Nat) :
    (complexAccepts db s = true ∧ complexOf db (.str s) = .ok ()) ∨
    (complexAccepts db s = false ∧ ∃ m, complexOf db (.str s) = .error (.valueError m)) := by
  unfold complexAccepts complexOf
  split
  · left; simp_all
  · rename_i e he
    right
    obtain ⟨m, rfl⟩ := complex_from_str_err he
    simp_all

theorem cellType_eq (db : UniDB) (f : Field) :
    cellType db f = match cellSpec db f with
      | some t => .ok t
      | Option.none => .error noneErr := by
  cases f with
  | str s =>
    rcases complexOf_str db s with ⟨h1, h2⟩ | ⟨h1, m, h2⟩
    · simp [cellType, cellSpec, h1, h2]
    · simp [cellType, cellSpec, h1, h2, catchVO, lenOf, Except.map]
  | float x => simp [cellType, complexOf, cellSpec]
  | none => simp [cellType, complexOf, cellSpec, catchVO, noneErr]

theorem cellSpec_ne_unset {db : UniDB} {f : Field} {t : ColType} (h : cellSpec db f = some t) :
    t ≠ .unset := by
  cases f with
  | str s =>
    simp only [cellSpec, Option.some.injEq] at h
    subst h
    split <;> simp
  | float x =>
    simp only [cellSpec, Option.some.injEq] at h
    subst h
    simp
  | none => simp [cellSpec] at h

/-! ### One row: `colStep` -/

/-- One row over the dict, entry by entry (a proof device, not part of the statement). -/
def stepAll (db : UniDB) (row : List Field) : ColTypes → Py ColTypes
  | [] => .ok []
  | (k, t) :: r =>
    match cellSpec db (cellAt row k) with
    | Option.none => .error noneErr
    | some x =>
      match stepAll db row r with
      | .error e => .error e
      | .ok r' => .ok (if x ≠ t then (if t = .unset then (k, x) :: r' else r') else (k, t) :: r')

theorem lookup_skip (done rest : ColTypes) (k : Nat) (h : k ∉ done.map (·.1)) :
    (done ++ rest).lookup k = rest.lookup k := by
  induction done with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == a) = false := by simp [h.1]
    have hne' : (a == k) = false := by simp [Ne.symm h.1]
    simp only [List.cons_append, List.lookup, hne, hne']
    exact ih h.2

theorem ctSet_skip (done rest : ColTypes) (k : Nat) (v : ColType) (h : k ∉ done.map (·.1)) :
    ctSet (done ++ rest) k v = done ++ ctSet rest k v := by
  induction done with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [ctSet, Ne.symm h.1, ih h.2]

theorem ctDel_skip (done rest : ColTypes) (k : Nat) (h : k ∉ done.map (·.1)) :
    ctDel (done ++ rest) k = done ++ ctDel rest k := by
  induction done with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [ctDel, Ne.symm h.1, ih h.2]

theorem colStep_eq (db : UniDB) (row : List Field) : ∀ (todo done : ColTypes),
    (∀ k ∈ todo.map (·.1), k < row.length) → (todo.map (·.1)).Nodup →
    (∀ k ∈ todo.map (·.1), k ∉ done.map (·.1)) →
    colStep db row (todo.map (·.1)) (done ++ todo) = (stepAll db row todo).map (done ++ ·) := by
  intro todo
  induction todo with
  | nil => intro done _ _ _; simp [colStep, stepAll, Except.map]
  | cons p r ih =>
    intro done hlt hnd hdis
    obtain ⟨k, t⟩ := p
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hlt hnd hdis
    have hk : row[k]? = some (cellAt row k) := by
      simp [cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt.1]
    have hmap : ((k, t) :: r).map (·.1) = k :: r.map (·.1) := rfl
    have hdisx : ∀ y : ColType, ∀ k' ∈ r.map (·.1), k' ∉ (done ++ [(k, y)]).map (fun p : Nat × ColType => p.1) := by
      intro y k' hk' hm
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact hdis.2 k' hk' hm
      · exact hnd.1 (hm ▸ hk')
    have hl : (done ++ (k, t) :: r).lookup k = some t := by
      rw [lookup_skip _ _ _ hdis.1]; simp [List.lookup]
    rw [hmap]
    cases hc : cellSpec db (cellAt row k) with
    | none =>
      simp only [colStep, hk, cellType_eq, hc, stepAll, Except.map]
    | some x =>
      simp only [colStep, hk, cellType_eq, hc, hl, stepAll]
      by_cases hxt : x = t
      · subst hxt
        simp only [ne_eq, not_true_eq_false, ite_false]
        have := ih (done ++ [(k, x)]) hlt.2 hnd.2 (hdisx x)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        rw [this]
        cases stepAll db row r <;> simp [Except.map]
      · by_cases htu : t = .unset
        · subst htu
          simp only [ne_eq, hxt, not_false_eq_true, ite_true]
          rw [ctSet_skip _ _ _ _ hdis.1]
          simp only [ctSet, ↓reduceIte]
          have := ih (done ++ [(k, x)]) hlt.2 hnd.2 (hdisx x)
          simp only [List.append_assoc, List.cons_append, List.nil_append] at this
          rw [this]
          cases stepAll db row r <;> simp [Except.map]
        · simp only [ne_eq, hxt, not_false_eq_true, ite_true, htu, ite_false]
          rw [ctDel_skip _ _ _ hdis.1]
          simp only [ctDel, ↓reduceIte]
          have := ih done hlt.2 hnd.2 hdis.2
          rw [this]
          cases stepAll db row r <;> simp [Except.map]

/-! ### The dict after some rows -/

/-- The entry of column `col` after the rows `A`, if it is still there. -/
def colState (db : UniDB) (A : List (List Field)) (col : Nat) : Option (Nat × ColType) :=
  if uniform (cellsOf db A col) then some (col, agreed db A col) else Option.none

theorem cellSpec_none_iff (db : UniDB) (f : Field) : cellSpec db f = Option.none ↔ f = .none := by
  cases f <;> simp [cellSpec]

theorem cellsOf_snoc (db : UniDB) (A : List (List Field)) (row : List Field) (col : Nat) :
    cellsOf db (A ++ [row]) col = cellsOf db A col ++ [cellSpec db (cellAt row col)] := by
  simp [cellsOf]

theorem colState_bad {db : UniDB} {A : List (List Field)} {col : Nat} (row : List Field)
    (h : uniform (cellsOf db A col) = false) : colState db (A ++ [row]) col = Option.none := by
  unfold colState
  rw [cellsOf_snoc]
  cases A with
  | nil => simp [cellsOf, uniform] at h
  | cons a A =>
    simp only [cellsOf, List.map_cons, uniform, Bool.and_eq_false_iff] at h
    simp only [cellsOf, List.map_cons, List.cons_append, uniform, List.map_append, List.map_cons,
      List.map_nil, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    rcases h with h | h <;> simp [h]

theorem colState_good {db : UniDB} {A : List (List Field)} {col : Nat} {row : List Field} {x : ColType}
    (h : uniform (cellsOf db A col) = true) (hx : cellSpec db (cellAt row col) = some x) :
    colState db (A ++ [row]) col =
      if x ≠ agreed db A col then
        (if agreed db A col = .unset then some (col, x) else Option.none)
      else some (col, agreed db A col) := by
  unfold colState
  rw [cellsOf_snoc]
  have hxu := cellSpec_ne_unset hx
  cases A with
  | nil =>
    simp [cellsOf, uniform, agreed, hx, hxu]
  | cons a A =>
    simp only [cellsOf, List.map_cons, uniform, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
    have hyu := cellSpec_ne_unset hy
    have hag : agreed db (a :: A) col = y := by simp [agreed, hy]
    have hag' : agreed db ((a :: A) ++ [row]) col = y := by simp [agreed, hy]
    rw [hag, hag']
    simp only [cellsOf, List.map_cons, List.cons_append, uniform, List.map_append, List.map_cons,
      List.map_nil, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hy, hx,
      Option.isSome_some, Bool.true_and]
    have h2' : (List.map (fun r => cellSpec db (cellAt r col)) A).all (· == some y) = true := by
      rw [List.all_eq_true]; intro z hz; have := h2 z hz; rw [hy] at this; exact this
    rw [h2']
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, hyu]

theorem stepAll_state (db : UniDB) (A : List (List Field)) (row : List Field) : ∀ L : List Nat,
    stepAll db row (L.filterMap (colState db A)) =
      if L.any (fun col => cellAt row col == .none && uniform (cellsOf db A col)) then .error noneErr
      else .ok (L.filterMap (colState db (A ++ [row]))) := by
  intro L
  induction L with
  | nil => simp [stepAll]
  | cons col L ih =>
    by_cases hu : uniform (cellsOf db A col) = true
    · have hcs : colState db A col = some (col, agreed db A col) := by simp [colState, hu]
      simp only [List.filterMap_cons, hcs, stepAll, List.any_cons, hu, Bool.and_true]
      cases hc : cellSpec db (cellAt row col) with
      | none =>
        have := (cellSpec_none_iff db _).mp hc
        simp [this]
      | some x =>
        have hne : (cellAt row col == .none) = false := by
          have : cellAt row col ≠ .none := fun h' => by
            rw [h'] at hc; simp [cellSpec] at hc
          simpa using this
        simp only [hne, Bool.false_or]
        rw [ih, colState_good hu hc]
        by_cases hany : L.any (fun col => cellAt row col == .none && uniform (cellsOf db A col)) = true
        · simp [hany]
        · simp only [hany, Bool.false_eq_true, ite_false]
          by_cases hxt : x = agreed db A col
          · simp [hxt]
          · by_cases ht : agreed db A col = .unset
            · have := cellSpec_ne_unset hc; simp [hxt, ht, this]
            · simp [hxt, ht]
    · have hu' : uniform (cellsOf db A col) = false := by simpa using hu
      have hcs : colState db A col = Option.none := by simp [colState, hu']
      simp only [List.filterMap_cons, hcs, colState_bad row hu', List.any_cons, hu', Bool.and_false,
        Bool.false_or]
      exact ih

/-! ### The rows -/

/-- The dict after the rows `A`. -/
def stateOf (db : UniDB) (columns : Nat) (A : List (List Field)) : ColTypes :=
  (List.range columns).filterMap (colState db A)

theorem keys_state (db : UniDB) (A : List (List Field)) : ∀ L : List Nat,
    (L.filterMap (colState db A)).map (·.1) = L.filter fun col => uniform (cellsOf db A col) := by
  intro L
  induction L with
  | nil => rfl
  | cons col L ih =>
    by_cases hu : uniform (cellsOf db A col) = true
    · simp [colState, hu, List.filter_cons, ih]
    · have hu' : uniform (cellsOf db A col) = false := by simpa using hu
      simp [colState, hu', List.filter_cons, ih]

theorem hitFrom_append (db : UniDB) (columns : Nat) : ∀ (B A C : List (List Field)),
    hitFrom db columns A (B ++ C) = (hitFrom db columns A B || hitFrom db columns (A ++ B) C) := by
  intro B
  induction B with
  | nil => intro A C; simp [hitFrom]
  | cons r B ih =>
    intro A C
    simp only [List.cons_append, hitFrom, ih, Bool.or_assoc, List.append_assoc, List.singleton_append,
      List.nil_append]

theorem hhRows_eq (db : UniDB) (d : Dialect) (fuel columns : Nat) : ∀ (calls checked : Nat) (c : RCtx)
    (A : List (List Field)), checked + calls = 22 → checked ≤ 21 → hitFrom db columns [] A = false →
    hhRows db d fuel columns calls checked c (stateOf db columns A) =
      (let rows := readRows d fuel calls c
       let Q := A ++ (rows.1.take (21 - checked)).filter (·.length == columns)
       if hitFrom db columns [] Q then .error noneErr
       else
         match rows.2 with
         | some e => .error e
         | Option.none => .ok (stateOf db columns Q)) := by
  intro calls
  induction calls with
  | zero => intro checked c A h1 h2 _; omega
  | succ calls ih =>
    intro checked c A h1 h2 hA
    simp only [hhRows, readRows]
    split
    next _ e heq => simp [heq, hA]
    next _ heq => simp [heq, hA]
    next c' row heq =>
      simp only [heq]
      by_cases hch : checked > 20
      · have hc21 : checked = 21 := by omega
        have hc0 : calls = 0 := by omega
        subst hc21 hc0
        simp [readRows, hA]
      · have htake : 21 - checked = (20 - checked) + 1 := by omega
        simp only [hch, if_false, htake, List.take_succ_cons]
        by_cases hlen : row.length = columns
        · simp only [hlen, ne_eq, not_true_eq_false, ite_false]
          have hkeys := keys_state db A (List.range columns)
          have hcs := colStep_eq db row (stateOf db columns A) []
            (by
              intro k hk
              rw [stateOf, hkeys, List.mem_filter, List.mem_range] at hk
              omega)
            (by rw [stateOf, hkeys]; exact (List.nodup_range).filter _)
            (by simp)
          simp only [List.nil_append] at hcs
          rw [hcs, stateOf, stepAll_state]
          have hfilt : (row :: (readRows d fuel calls c').1.take (20 - checked)).filter
              (·.length == columns) =
              row :: ((readRows d fuel calls c').1.take (20 - checked)).filter (·.length == columns) := by
            simp [List.filter_cons, hlen]
          rw [hfilt]
          have hsplit : ∀ X : List (List Field), hitFrom db columns [] (A ++ row :: X) =
              (hitFrom db columns [] A || rowHit db columns A row ||
                hitFrom db columns (A ++ [row]) X) := by
            intro X
            rw [hitFrom_append]
            simp [hitFrom, Bool.or_assoc]
          by_cases hany : (List.range columns).any
              (fun col => cellAt row col == .none && uniform (cellsOf db A col)) = true
          · have hrh : rowHit db columns A row = true := hany
            simp [hany, hsplit, hrh, Except.map]
          · have hrh : rowHit db columns A row = false := by simpa [rowHit] using hany
            simp only [hany, Bool.false_eq_true, ite_false, Except.map]
            have hA' : hitFrom db columns [] (A ++ [row]) = false := by
              rw [hitFrom_append]; simp [hitFrom, hA, hrh]
            have := ih (checked + 1) c' (A ++ [row]) (by omega) (by omega) hA'
            simp only [stateOf] at this
            rw [this]
            have h20 : 21 - (checked + 1) = 20 - checked := by omega
            simp only [h20, List.append_assoc, List.cons_append, List.nil_append, stateOf]
        · have hfilt : (row :: (readRows d fuel calls c').1.take (20 - checked)).filter
              (·.length == columns) =
              ((readRows d fuel calls c').1.take (20 - checked)).filter (·.length == columns) := by
            simp [List.filter_cons, hlen]
          simp only [hlen, ne_eq, not_false_eq_true, ite_true, hfilt]
          have := ih (checked + 1) c' A (by omega) (by omega) hA
          rw [this]
          have h20 : 21 - (checked + 1) = 20 - checked := by omega
          simp only [h20]

/-! ### The vote -/

theorem voteLoop_cons (db : UniDB) (header : List Field) (col : Nat) (h : Field) (t : ColType)
    (rest : ColTypes) (acc : Int) (hh0 : header[col]? = some h) :
    voteLoop db header ((col, t) :: rest) acc =
      match voteCol db h t with
      | .error e => .error e
      | .ok v => voteLoop db header rest (acc + v) := by
  cases t with
  | len n =>
    cases h with
    | str s =>
      by_cases hn : s.length = n
      · simp [voteLoop, hh0, voteCol, lenOf, hn, Int.sub_eq_add_neg]
      · simp [voteLoop, hh0, voteCol, lenOf, hn]
    | float x => simp [voteLoop, hh0, voteCol, lenOf]
    | none => simp [voteLoop, hh0, voteCol, lenOf]
  | cplx =>
    cases h with
    | str s =>
      rcases complexOf_str db s with ⟨h1, h2⟩ | ⟨h1, m, h2⟩
      · simp [voteLoop, hh0, voteCol, callColType, h1, h2, Int.sub_eq_add_neg]
      · simp [voteLoop, hh0, voteCol, callColType, h1, h2, catchVT]
    | float x => simp [voteLoop, hh0, voteCol, callColType, complexOf, Int.sub_eq_add_neg]
    | none => simp [voteLoop, hh0, voteCol, callColType, complexOf, catchVT]
  | unset => simp [voteLoop, hh0, voteCol, callColType, catchVT]

theorem voteLoop_eq (db : UniDB) (header : List Field) (Q : List (List Field)) : ∀ (L : List Nat) (acc : Int),
    (∀ col ∈ L, col < header.length) →
    voteLoop db header (L.filterMap (colState db Q)) acc =
      ((L.filter fun col => uniform (cellsOf db Q col)).mapM
        fun col => voteCol db (cellAt header col) (agreed db Q col)).map (fun l => acc + l.sum) := by
  intro L
  induction L with
  | nil => intro acc _; simp [voteLoop, Except.map, pure, Except.pure]
  | cons col L ih =>
    intro acc hL
    simp only [List.mem_cons, forall_eq_or_imp] at hL
    by_cases hu : uniform (cellsOf db Q col) = true
    · have hh0 : header[col]? = some (cellAt header col) := by
        simp [cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL.1]
      simp only [List.filterMap_cons, colState, hu, ite_true, List.filter_cons, List.mapM_cons]
      rw [voteLoop_cons db header col _ _ _ acc hh0]
      cases voteCol db (cellAt header col) (agreed db Q col) with
      | error e => simp [Except.map, bind, Except.bind]
      | ok v =>
        simp only [ih (acc + v) hL.2]
        cases (L.filter fun col => uniform (cellsOf db Q col)).mapM
          (fun col => voteCol db (cellAt header col) (agreed db Q col)) <;>
          simp [Except.map, bind, Except.bind, pure, Except.pure, Int.add_assoc]
    · have hu' : uniform (cellsOf db Q col) = false := by simpa using hu
      simp only [List.filterMap_cons, colState, hu', Bool.false_eq_true, ite_false, List.filter_cons]
      exact ih acc hL.2

/-! ### The whole body -/

theorem state_nil (db : UniDB) (columns : Nat) :
    (List.range columns).map (fun i => (i, ColType.unset)) = stateOf db columns [] := by
  have h : ∀ L : List Nat, L.map (fun i => (i, ColType.unset)) = L.filterMap (colState db []) := by
    intro L
    induction L with
    | nil => rfl
    | cons col L ih => simp [colState, cellsOf, uniform, agreed, ih]
  exact h _

theorem hasHeader_spec : HasHeaderSpec := by
  intro db reg limit fuel sample sniffed
  cases sniffed with
  | error e => rfl
  | ok o =>
    simp only [hasHeader, bind, Except.bind]
    cases csvReader reg limit ⟨[iterObj (ioSteps sample), o], []⟩ with
    | error e => rfl
    | ok p =>
      obtain ⟨d, c⟩ := p
      simp only
      split
      next _ e heq => simp [heq]
      next _ heq => simp [heq]
      next c' header heq =>
        simp only [heq]
        rw [state_nil db header.length, hhRows_eq db d fuel header.length 22 0 c' [] (by omega) (by omega) rfl]
        simp only [List.nil_append, Nat.sub_zero]
        by_cases hh : hitFrom db header.length []
            ((List.take 21 (readRows d fuel 22 c').1).filter (·.length == header.length)) = true
        · simp [hh]
        · simp only [hh, Bool.false_eq_true, ite_false]
          cases (readRows d fuel 22 c').2 with
          | some e => rfl
          | none =>
            simp only [stateOf]
            rw [voteLoop_eq db header _ (List.range header.length) 0 (by simp)]
            cases (((List.range header.length).filter fun col => uniform (cellsOf db
                ((List.take 21 (readRows d fuel 22 c').1).filter (·.length == header.length)) col)).mapM
                fun col => voteCol db (cellAt header col)
                  (agreed db ((List.take 21 (readRows d fuel 22 c').1).filter (·.length == header.length)) col)) <;>
              simp [Except.map, pure, Except.pure]

/-! ### Instances, checked on CPython 3.15.2

`csv.excel` stands for what `sniff` returned (a subclass overriding `sniff`). Each pins a part of the
body that a plausible wrong version gets wrong, and each answer is what 3.15.2 prints. -/

def excelCls : Obj := dialectClass "excel" [44] [13, 10] QUOTE_MINIMAL
def notNullCls : Obj := dialectClass "D" [44] [13, 10] QUOTE_NOTNULL
def asciiDb : UniDB := { isSpace := fun _ => false, toDecimal := fun _ => Option.none }

def hhAt (s : String) (o : Obj) : Py Bool :=
  hasHeader asciiDb initialRegistry 131072 64 (strToList s) (.ok o)

/-- 21 data rows are read: the 21st, `x`, drops the column (`checked > 19` would keep it). -/
theorem hh_window_21 :
    hhAt "h\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\nx\n" excelCls = .ok false := by
  decide +kernel

/-- The 22nd data row is fetched but not looked at. -/
theorem hh_window_22 :
    hhAt "h\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\n1\nx\n" excelCls = .ok true := by
  decide +kernel

/-- A tie is not a header (`>= 0` would say it is), and `complex('j')` is accepted. -/
theorem hh_tie : hhAt "i,j\n1,2\n3,4\n" excelCls = .ok false := by decide +kernel

/-- With no full-width data row each column is `None`, and calling it is the caught `TypeError`. -/
theorem hh_unset : hhAt "1,2\n" excelCls = .ok true := by decide +kernel

/-- A length column votes against a header cell of the same length. -/
theorem hh_len : hhAt "ab,cd\nxy,zw\n" excelCls = .ok false := by decide +kernel

/-- Inconsistent types drop the column: a mixed column cannot vote. -/
theorem hh_mixed : hhAt "ab,c\nxy,1\n12,2\n" excelCls = .ok true := by decide +kernel

/-- A `None` cell under `QUOTE_NOTNULL` is the uncaught `TypeError` of `complex(None)`. -/
theorem hh_none_cell : hhAt "a,b\n,1\n" notNullCls = .error noneErr := by decide +kernel

/-- An empty sample: `next(rdr)` raises `StopIteration`. -/
theorem hh_empty : hhAt "" excelCls = .error .stopIteration := by decide +kernel

end PyLean.TextLibs.Csv
