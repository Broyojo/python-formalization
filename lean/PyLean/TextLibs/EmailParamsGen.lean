import PyLean.TextLibs.EmailParamsSpec

/-!
`MimeParameters.params` (Lib/email/_header_value_parser.py:755-827, CPython 3.15.2) over every
list of parameters, against a reference written from the comments at :757-761 and :776-778
rather than from the loop: names in order of first appearance, the parts of a name in the
stable order of their section numbers (`List.mergeSort`, not the model's insertion), and a part
used iff it is extended or its section number is the number of parts used before it.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## Stable sorting by section number -/

def secLe (a b : Nat × Nat) : Bool := decide (a.1 ≤ b.1)

/-- The stable sort by section number (`sorted(parts, key=itemgetter(0))`, :773), as the
library's merge sort. -/
def stableSort (P : List (Nat × Nat)) : List (Nat × Nat) := P.mergeSort secLe

theorem stable_unique : ∀ (A B : List (Nat × Nat)),
    A.Pairwise (fun a b => a.1 ≤ b.1) → B.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ k, A.filter (·.1 == k) = B.filter (·.1 == k)) → A = B
  | [], B, _, _, h => by
    cases B with
    | nil => rfl
    | cons b B =>
      have := h b.1
      simp at this
  | a :: A, B, hA, hB, h => by
    have haB : a ∈ B := by
      have := h a.1
      have hm : a ∈ (a :: A).filter (·.1 == a.1) := by simp
      rw [this] at hm
      exact (List.mem_filter.mp hm).1
    cases B with
    | nil => simp at haB
    | cons b B =>
      have hbA : b ∈ a :: A := by
        have := h b.1
        have hm : b ∈ (b :: B).filter (·.1 == b.1) := by simp
        rw [← this] at hm
        exact (List.mem_filter.mp hm).1
      rw [List.pairwise_cons] at hA hB
      have h1 : b.1 ≤ a.1 := by
        rcases List.mem_cons.mp haB with h' | h'
        · rw [h']; exact Nat.le_refl _
        · exact hB.1 a h'
      have h2 : a.1 ≤ b.1 := by
        rcases List.mem_cons.mp hbA with h' | h'
        · rw [h']; exact Nat.le_refl _
        · exact hA.1 b h'
      have hk : a.1 = b.1 := by omega
      have hab : a = b := by
        have := h a.1
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, hk] at this
        exact (List.cons.inj this).1
      subst hab
      congr 1
      apply stable_unique A B hA.2 hB.2
      intro k
      have := h k
      simp only [List.filter_cons] at this
      split at this
      · exact (List.cons.inj this).2
      · exact this

theorem mem_insByKey (x : Nat × Nat) : ∀ (l : List (Nat × Nat)) (z : Nat × Nat),
    z ∈ insByKey x l → z = x ∨ z ∈ l
  | [], z, h => by simp [insByKey] at h; exact .inl h
  | y :: ys, z, h => by
    unfold insByKey at h
    split at h
    · simp only [List.mem_cons] at h; rcases h with h | h | h
      · exact .inl h
      · exact .inr (by simp [h])
      · exact .inr (by simp [h])
    · simp only [List.mem_cons] at h; rcases h with h | h
      · exact .inr (by simp [h])
      · rcases mem_insByKey x ys z h with h' | h'
        · exact .inl h'
        · exact .inr (by simp [h'])

theorem insByKey_pairwise (x : Nat × Nat) : ∀ (acc : List (Nat × Nat)),
    acc.Pairwise (fun a b => a.1 ≤ b.1) → (insByKey x acc).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => by simp [insByKey]
  | y :: ys, h => by
    unfold insByKey
    rw [List.pairwise_cons] at h
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := h.1 z hz; omega
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, insByKey_pairwise x ys h.2⟩
      intro z hz
      rcases mem_insByKey x ys z hz with rfl | hz
      · omega
      · exact h.1 z hz

theorem insByKey_filter (x : Nat × Nat) (k : Nat) : ∀ (acc : List (Nat × Nat)),
    acc.Pairwise (fun a b => a.1 ≤ b.1) →
    (insByKey x acc).filter (·.1 == k) = acc.filter (·.1 == k) ++ (if x.1 == k then [x] else [])
  | [], _ => by simp [insByKey]; split <;> simp_all
  | y :: ys, h => by
    unfold insByKey
    rw [List.pairwise_cons] at h
    split
    · rename_i hxy
      have hn : (ys.filter (·.1 == k)) = [] ∨ x.1 ≠ k := by
        by_cases hk : x.1 = k
        · left; rw [List.filter_eq_nil_iff]; intro z hz; have := h.1 z hz; simp; omega
        · exact .inr hk
      by_cases hk : x.1 = k
      · have hyk : y.1 ≠ k := by omega
        rcases hn with hn | hn
        · simp [List.filter_cons, hk, hyk, hn]
        · exact absurd hk hn
      · by_cases hyk : y.1 = k <;> simp [List.filter_cons, hk, hyk]
    · rw [List.filter_cons, List.filter_cons, insByKey_filter x k ys h.2]
      split <;> simp

theorem sortParts_props (P : List (Nat × Nat)) :
    (sortParts P).Pairwise (fun a b => a.1 ≤ b.1) ∧
    ∀ k, (sortParts P).filter (·.1 == k) = P.filter (·.1 == k) := by
  suffices ∀ (acc : List (Nat × Nat)) (pre : List (Nat × Nat)),
      acc.Pairwise (fun a b => a.1 ≤ b.1) → (∀ k, acc.filter (·.1 == k) = pre.filter (·.1 == k)) →
      (P.foldl (fun acc x => insByKey x acc) acc).Pairwise (fun a b => a.1 ≤ b.1) ∧
      ∀ k, (P.foldl (fun acc x => insByKey x acc) acc).filter (·.1 == k) = (pre ++ P).filter (·.1 == k) by
    simpa [sortParts] using this [] [] (by simp) (by simp)
  induction P with
  | nil => intro acc pre h1 h2; simpa using ⟨h1, h2⟩
  | cons x P ih =>
    intro acc pre h1 h2
    have := ih (insByKey x acc) (pre ++ [x]) (insByKey_pairwise x acc h1) (by
      intro k; rw [insByKey_filter x k acc h1, h2 k, List.filter_append]; simp [List.filter_cons])
    simpa using this

theorem mergeSort_props (P : List (Nat × Nat)) :
    (stableSort P).Pairwise (fun a b => a.1 ≤ b.1) ∧
    ∀ k, (stableSort P).filter (·.1 == k) = P.filter (·.1 == k) := by
  have trans : ∀ a b c : Nat × Nat, secLe a b → secLe b c → secLe a c := by
    intro a b c h1 h2; simp [secLe] at *; omega
  have total : ∀ a b : Nat × Nat, (secLe a b || secLe b a) := by
    intro a b; simp [secLe]; omega
  refine ⟨?_, ?_⟩
  · have := List.pairwise_mergeSort trans total P
    exact this.imp (fun h => by simpa [secLe] using h)
  · intro k
    have hs : List.Sublist (P.filter (·.1 == k)) (stableSort P) := by
      apply List.sublist_mergeSort trans total
      · have hc : ∀ l : List (Nat × Nat), (∀ x ∈ l, x.1 = k) → l.Pairwise (fun a b => secLe a b = true) := by
          intro l; induction l with
          | nil => intro _; exact List.Pairwise.nil
          | cons y ys ih =>
            intro hl
            refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (fun x hx => hl x (by simp [hx]))⟩
            have := hl y (by simp); have := hl z (by simp [hz]); simp [secLe]; omega
        exact hc _ (fun x hx => by simpa using (List.mem_filter.mp hx).2)
      · exact List.filter_sublist
    have h2 : List.Sublist ((P.filter (·.1 == k)).filter (·.1 == k)) ((stableSort P).filter (·.1 == k)) :=
      hs.filter _
    rw [List.filter_filter, List.filter_congr (q := fun x => x.1 == k) (fun _ _ => by simp)] at h2
    have hp : List.Perm ((stableSort P).filter (·.1 == k)) (P.filter (·.1 == k)) :=
      (List.mergeSort_perm P secLe).filter _
    exact (h2.eq_of_length hp.length_eq.symm).symm

theorem sortParts_eq (P : List (Nat × Nat)) : sortParts P = stableSort P := by
  obtain ⟨a1, a2⟩ := sortParts_props P
  obtain ⟨b1, b2⟩ := mergeSort_props P
  exact stable_unique _ _ a1 b1 (fun k => by rw [a2, b2])

/-! ## The reference -/

/-- What `params` reads of an element (`PView`), or `none` for an element it skips: one whose
type does not end in `parameter` (:764-765), or one whose type does but whose first element is
not an 'attribute' (:766-767), as the `InvalidParameter` of `get_invalid_parameter` starting
with a misplaced special or CFWS. -/
structure PV where
  name : Str
  sec : Nat
  ext : Bool
  pv : Option Str
  deriving Inhabited

def ElemV (t : Tok) : Option PV → Prop
  | none => endsW t.ty "parameter" = false ∨
      ∃ c ty k0 ks ds a, t = .node c ty (k0 :: ks) ds a ∧ k0.ty ≠ "attribute"
  | some v => PView t v.name v.sec v.ext v.pv

/-- Element by element, `ElemV`. -/
inductive AllV : List Tok → List (Option PV) → Prop
  | nil : AllV [] []
  | cons {t : Tok} {o : Option PV} {ts : List Tok} {os : List (Option PV)} :
      ElemV t o → AllV ts os → AllV (t :: ts) (o :: os)

/-- Names in order of first appearance: a name is added the first time it is seen. -/
def firstNames (ns : List Str) : List Str :=
  ns.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []

/-- Each parameter's name, section number and position. -/
def entries (vs : List (Option PV)) : List (Str × (Nat × Nat)) :=
  vs.zipIdx.filterMap (fun x => x.1.map (fun v => (v.name, (v.sec, x.2))))

/-- The (section, position) of every parameter of one name, in order of appearance. -/
def occ (vs : List (Option PV)) (n : Str) : List (Nat × Nat) :=
  ((entries vs).filter (·.1 == n)).map (·.2)

def viewAt (vs : List (Option PV)) (j : Nat) : PV := (vs.getD j none).getD default

/-- A used part's value: its `param_value`, decoded (`decodeExt`, :802-824, pinned for each
codec outcome by `MimeParametersSpec` 2) when extended, with the `UndecodableBytesDefect`
flag. -/
def partOut (cfg : Cfg) (cs : Str) (v : PV) : EPy (Option Str × Bool) :=
  if v.ext then
    match decodeExt cfg cs v.pv with
    | .ok (s, u) => .ok (some s, u)
    | .error e => .error e
  else .ok (v.pv, false)

/-- The first error of a list of outcomes, else all the results. -/
def seqE {α : Type} : List (EPy α) → EPy (List α)
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok a :: r =>
    match seqE r with
    | .ok xs => .ok (a :: xs)
    | .error e => .error e

/-- One part, in section order, given which of the parts before it were used: it is used iff
it is extended or its section number is the number of parts used before it (RFC 2231
continuations count 0, 1, 2, ...; "ignore duplicate parameters ... ignore gaps", :776-778);
an unused part gets 'duplicate parameter name; duplicate ignored', a used one whose number is
not that count gets 'inconsistent RFC2231 parameter numbering', and an undecodable one the
`UndecodableBytesDefect`. -/
def refStep (cfg : Cfg) (cs : Str) (vs : List (Option PV))
    (st : List Tok × List Bool × List (EPy (Option Str × Bool))) (q : Nat × Nat) :
    List Tok × List Bool × List (EPy (Option Str × Bool)) :=
  let v := viewAt vs q.2
  let n := st.2.1.count true
  if v.ext || q.1 == n then
    let ks := if q.1 != n then addDefectAt q.2 inconsistentNum st.1 else st.1
    let o := partOut cfg cs v
    let ks := match o with
      | .ok (_, true) => addDefectAt q.2 undecodableD ks
      | _ => ks
    (ks, st.2.1 ++ [true], st.2.2 ++ [o])
  else (addDefectAt q.2 dupIgnored st.1, st.2.1 ++ [false], st.2.2)

/-- One name: its parts stably sorted by section number; the charset of the first; when the
first is not extended and the second also has section 0, only the first, with 'duplicate
parameter name; duplicate(s) ignored' on the second (:779-783); the used parts' values
joined (`joinParts`, `''.join`, :826), or the first error. -/
def nameRef (cfg : Cfg) (vs : List (Option PV)) (P : List (Nat × Nat)) (ks : List Tok) :
    List Tok × EPy Str :=
  let Q := stableSort P
  let q0 := Q.headD (0, 0)
  let cs := charsetOfP (ks.getD q0.2 default)
  let trunc := !(viewAt vs q0.2).ext && 1 < Q.length && (Q.getD 1 (0, 0)).1 == 0
  let Q' := if trunc then Q.take 1 else Q
  let ks := if trunc then addDefectAt (Q.getD 1 (0, 0)).2 dupsIgnored ks else ks
  let R := Q'.foldl (refStep cfg cs vs) (ks, [], [])
  (R.1, match seqE R.2.2 with
    | .ok xs => joinParts (xs.map (·.1))
    | .error e => .error e)

/-- The names in order, stopping at the first that raises. -/
def namesRef (cfg : Cfg) (vs : List (Option PV)) :
    List Str → List Tok → List (Str × Str) → List (Str × Str) × Option EExc × List Tok
  | [], ks, out => (out, none, ks)
  | n :: ns, ks, out =>
    match nameRef cfg vs (occ vs n) ks with
    | (ks', .ok v) => namesRef cfg vs ns ks' (out ++ [(n, v)])
    | (ks', .error e) => (out, some e, ks')

def paramsRef (cfg : Cfg) (vs : List (Option PV)) (ks : List Tok) :
    List (Str × Str) × Option EExc × List Tok :=
  namesRef cfg vs (firstNames ((entries vs).map (·.1))) ks []

/-! ## Grouping -/

def insG (acc : List (Str × List (Nat × Nat))) (x : Str × (Nat × Nat)) : List (Str × List (Nat × Nat)) :=
  if acc.any (·.1 == x.1) then acc.map (fun p => if p.1 == x.1 then (p.1, p.2 ++ [x.2]) else p)
  else acc ++ [(x.1, [x.2])]

theorem ty_addDefect (t : Tok) (d : Defect) : (t.addDefect d).ty = t.ty := by
  cases t <;> rfl

theorem elemV_addDefect {t : Tok} {o : Option PV} (h : ElemV t o) (d : Defect) : ElemV (t.addDefect d) o := by
  cases o with
  | none =>
    simp only [ElemV] at h ⊢
    rcases h with h | ⟨c, ty, k0, ks, ds, a, rfl, hk⟩
    · left; rw [ty_addDefect]; exact h
    · right; exact ⟨c, ty, k0, ks, ds ++ [d], a, rfl, hk⟩
  | some v => exact view_addDefect h d

theorem forall2_modify {ks : List Tok} {vs : List (Option PV)} (h : AllV ks vs) (d : Defect) :
    ∀ i, AllV (ks.modify i (Tok.addDefect d)) vs := by
  induction h with
  | nil => intro i; simp only [List.modify_nil]; exact .nil
  | cons hx hr ih =>
    intro i
    cases i with
    | zero => simp only [List.modify_zero_cons]; exact .cons (elemV_addDefect hx d) hr
    | succ i => simp only [List.modify_succ_cons]; exact .cons hx (ih i)

theorem forall2_addDefectAt {ks : List Tok} {vs : List (Option PV)} (h : AllV ks vs)
    (i : Nat) (d : Defect) : AllV (addDefectAt i d ks) vs := forall2_modify h d i

theorem forall2_getD {ks : List Tok} {vs : List (Option PV)} (h : AllV ks vs) :
    ∀ (j : Nat) (v : PV), vs.getD j none = some v → PView (ks.getD j default) v.name v.sec v.ext v.pv := by
  induction h with
  | nil => intro j v hv; simp at hv
  | cons hx _ ih =>
    intro j v hv
    cases j with
    | zero => simp at hv ⊢; subst hv; exact hx
    | succ j => simp at hv ⊢; exact ih j v (by simpa using hv)

theorem group_skip_nonattr {c : LC} {ty : String} {k0 : Tok} {ks : List Tok} {ds : List Defect}
    {a : List (String × AV)} (hk : k0.ty ≠ "attribute") (ts : List Tok) (i : Nat)
    (acc : List (Str × List (Nat × Nat))) :
    groupLoop (.node c ty (k0 :: ks) ds a :: ts) i acc = groupLoop ts (i + 1) acc := by
  have : (k0.ty != "attribute") = true := by simpa using hk
  have hty : (Tok.node c ty (k0 :: ks) ds a).ty = ty := rfl
  cases h : endsW ty "parameter" <;> simp [groupLoop, hty, h, this]

theorem groupLoop_views : ∀ {ks : List Tok} {vs : List (Option PV)}, AllV ks vs →
    ∀ (i : Nat) (acc : List (Str × List (Nat × Nat))),
    groupLoop ks i acc = .ok (((vs.zipIdx i).filterMap
      (fun x => x.1.map (fun v => (v.name, (v.sec, x.2))))).foldl insG acc)
  | [], [], .nil, i, acc => by simp [groupLoop, pure, Except.pure]
  | t :: ts, o :: os, .cons hx hr, i, acc => by
    cases o with
    | none =>
      simp only [ElemV] at hx
      rcases hx with hx | ⟨c, ty, k0, ks, ds, a, rfl, hk⟩
      · rw [group_skip hx, groupLoop_views hr]
        simp [List.zipIdx_cons]
      · rw [group_skip_nonattr hk, groupLoop_views hr]
        simp [List.zipIdx_cons]
    | some v =>
      rw [group_view hx, groupLoop_views hr]
      simp [List.zipIdx_cons, insG]

theorem mem_foldl_fn (l : List Str) : ∀ (acc : List Str) (n : Str),
    n ∈ l.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) acc ↔ n ∈ acc ∨ n ∈ l := by
  induction l with
  | nil => intro acc n; simp
  | cons x l ih =>
    intro acc n
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i hc
      have : x ∈ acc := by simpa using hc
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (by simp [h])
      · rintro (h | h)
        · exact .inl h
        · simp at h; rcases h with rfl | h
          · exact .inl this
          · exact .inr h
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      exact or_assoc

theorem mem_firstNames (l : List Str) (n : Str) : n ∈ firstNames l ↔ n ∈ l := by
  unfold firstNames; rw [mem_foldl_fn]; simp

def gF (M : List (Str × (Nat × Nat))) : List (Str × List (Nat × Nat)) :=
  (firstNames (M.map (·.1))).map (fun n => (n, (M.filter (·.1 == n)).map (·.2)))

theorem insG_gF (M : List (Str × (Nat × Nat))) (x : Str × (Nat × Nat)) :
    insG (gF M) x = gF (M ++ [x]) := by
  have hfn : firstNames ((M ++ [x]).map (·.1)) =
      (if (firstNames (M.map (·.1))).contains x.1 then firstNames (M.map (·.1))
       else firstNames (M.map (·.1)) ++ [x.1]) := by
    simp [firstNames, List.foldl_append]
  have hany : (gF M).any (·.1 == x.1) = (firstNames (M.map (·.1))).contains x.1 := by
    simp only [gF, List.any_map, List.contains_eq_any_beq, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq]
    constructor <;> rintro ⟨a, h1, h2⟩ <;> exact ⟨a, h1, by rw [h2]⟩
  unfold insG
  rw [hany]
  simp only [gF]
  rw [hfn]
  split
  · rename_i hc
    simp only [List.map_map]
    apply List.map_congr_left
    intro n _
    simp only [Function.comp_apply, List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
    by_cases h : n = x.1
    · subst h; simp
    · have : (x.1 == n) = false := by simp; exact Ne.symm h
      simp [this, h]
  · rename_i hc
    have hx : x.1 ∉ M.map (·.1) := by
      intro hm; apply hc; simpa using (mem_firstNames _ _).mpr hm
    rw [List.map_append]
    congr 1
    · apply List.map_congr_left
      intro n hn
      have : n ≠ x.1 := by rintro rfl; exact hx ((mem_firstNames _ _).mp hn)
      have h2 : (x.1 == n) = false := by simp; exact Ne.symm this
      simp [List.filter_append, h2]
    · have : M.filter (·.1 == x.1) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha h; apply hx; exact List.mem_map.mpr ⟨a, ha, by simpa using h⟩
      simp [List.filter_append, this]

theorem foldl_insG (L : List (Str × (Nat × Nat))) : ∀ M, L.foldl insG (gF M) = gF (M ++ L) := by
  induction L with
  | nil => intro M; simp
  | cons x L ih => intro M; rw [List.foldl_cons, insG_gF, ih]; simp

theorem groupLoop_ref {ks : List Tok} {vs : List (Option PV)} (h : AllV ks vs) :
    groupLoop ks 0 [] = .ok ((firstNames ((entries vs).map (·.1))).map (fun n => (n, occ vs n))) := by
  rw [groupLoop_views h 0 []]
  have := foldl_insG ((vs.zipIdx 0).filterMap (fun x => x.1.map (fun v => (v.name, (v.sec, x.2))))) []
  have h0 : gF [] = [] := by simp [gF, firstNames]
  rw [h0] at this
  rw [this]
  rfl

/-! ## The parts loop -/

theorem seqE_append_ok {α : Type} : ∀ (l1 l2 : List (EPy α)) (xs : List α), seqE l1 = .ok xs →
    seqE (l1 ++ l2) = (match seqE l2 with | .ok ys => .ok (xs ++ ys) | .error e => .error e)
  | [], l2, xs, h => by
    simp only [seqE] at h; cases h; simp only [List.nil_append]; cases seqE l2 <;> rfl
  | .error e :: _, _, _, h => by simp [seqE] at h
  | .ok a :: r, l2, xs, h => by
    simp only [seqE] at h
    split at h
    · rename_i ys hr
      cases h
      simp only [List.cons_append, seqE, seqE_append_ok r l2 ys hr]
      cases seqE l2 <;> rfl
    · cases h

theorem seqE_append_err {α : Type} : ∀ (l1 l2 : List (EPy α)) (e : EExc), seqE l1 = .error e →
    seqE (l1 ++ l2) = .error e
  | [], _, _, h => by simp [seqE] at h
  | .error e' :: _, _, _, h => by simp only [seqE] at h; cases h; rfl
  | .ok a :: r, l2, e, h => by
    simp only [seqE] at h
    split at h
    · cases h
    · rename_i e' hr
      cases h
      simp only [List.cons_append, seqE, seqE_append_err r l2 e hr]

theorem refStep_outs (cfg : Cfg) (cs : Str) (vs : List (Option PV)) : ∀ (L : List (Nat × Nat)) st,
    ∃ extra, (L.foldl (refStep cfg cs vs) st).2.2 = st.2.2 ++ extra
  | [], st => ⟨[], by simp⟩
  | q :: L, st => by
    obtain ⟨e, he⟩ := refStep_outs cfg cs vs L (refStep cfg cs vs st q)
    simp only [List.foldl_cons, he]
    by_cases hc : ((viewAt vs q.2).ext || q.1 == st.2.1.count true) = true
    · exact ⟨partOut cfg cs (viewAt vs q.2) :: e, by simp [refStep, hc]⟩
    · exact ⟨e, by simp [refStep, hc]⟩

theorem refStep_allV (cfg : Cfg) (cs : Str) (vs : List (Option PV)) : ∀ (L : List (Nat × Nat)) st,
    AllV st.1 vs → AllV (L.foldl (refStep cfg cs vs) st).1 vs
  | [], _, h => h
  | q :: L, st, h => by
    simp only [List.foldl_cons]
    apply refStep_allV cfg cs vs L
    have h1 : ∀ c, AllV (if c = true then addDefectAt q.2 inconsistentNum st.1 else st.1) vs := by
      intro c; split
      · exact forall2_addDefectAt h _ _
      · exact h
    by_cases hc : ((viewAt vs q.2).ext || q.1 == st.2.1.count true) = true
    · simp only [refStep, hc, ↓reduceIte]
      split
      · exact forall2_addDefectAt (h1 _) _ _
      · exact h1 _
    · simp only [refStep, hc, Bool.false_eq_true, ↓reduceIte]
      exact forall2_addDefectAt h _ _

theorem viewAt_of {vs : List (Option PV)} {j : Nat} {v : PV} (h : vs.getD j none = some v) :
    viewAt vs j = v := by unfold viewAt; rw [h]; rfl

theorem parts_ref (cfg : Cfg) (cs : Str) (vs : List (Option PV)) : ∀ (L : List (Nat × Nat))
    (ks : List Tok) (used : List Bool) (outs : List (EPy (Option Str × Bool)))
    (xs : List (Option Str × Bool)),
    AllV ks vs → (∀ q ∈ L, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1) → seqE outs = .ok xs →
    (partsLoop cfg cs L ks (used.count true) (xs.map (·.1))).2 =
      (match seqE (L.foldl (refStep cfg cs vs) (ks, used, outs)).2.2 with
       | .ok ys => .ok (ys.map (·.1)) | .error e => .error e) ∧
    (∀ ys, seqE (L.foldl (refStep cfg cs vs) (ks, used, outs)).2.2 = .ok ys →
      (partsLoop cfg cs L ks (used.count true) (xs.map (·.1))).1 =
        (L.foldl (refStep cfg cs vs) (ks, used, outs)).1)
  | [], ks, used, outs, xs, _, _, ho => by
    simp [partsLoop, ho]
  | (sec, idx) :: L, ks, used, outs, xs, h, hq, ho => by
    obtain ⟨v, hv, hs⟩ := hq (sec, idx) (by simp)
    simp only at hs
    subst hs
    have hL : ∀ q ∈ L, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1 := fun q hm => hq q (by simp [hm])
    have hp := forall2_getD h idx v hv
    obtain ⟨he, hpv⟩ := view_parts hp
    have hva := viewAt_of hv
    simp only [List.foldl_cons]
    unfold partsLoop
    simp only [he, refStep, hva]
    by_cases hk : (v.ext || v.sec == used.count true) = true
    · have hk' : ((v.sec != used.count true) && !v.ext) = false := by
        cases hx : v.ext <;> simp_all
      simp only [hk', Bool.false_eq_true, ↓reduceIte, hk, hpv]
      cases hx : v.ext
      · -- unextended: then the section is the count
        have hsc : v.sec = used.count true := by simpa [hx] using hk
        have hcnt : (used ++ [true]).count true = used.count true + 1 := by simp
        have := parts_ref cfg cs vs L ks (used ++ [true]) (outs ++ [.ok (v.pv, false)]) (xs ++ [(v.pv, false)])
          h hL (by rw [seqE_append_ok outs _ xs ho]; rfl)
        rw [hcnt] at this
        simp only [List.map_append, List.map_cons, List.map_nil] at this
        simp only [partOut, hx, Bool.false_eq_true, ↓reduceIte, hsc, bne_self_eq_false]
        exact this
      · simp only [partOut, hx, ↓reduceIte]
        cases hd : decodeExt cfg cs v.pv with
        | error e =>
          simp only
          obtain ⟨ex, hex⟩ := refStep_outs cfg cs vs L
            ((if (v.sec != used.count true) = true then addDefectAt idx inconsistentNum ks else ks),
              used ++ [true], outs ++ [.error e])
          rw [hex]
          have : seqE (outs ++ [.error e] ++ ex) = .error e := by
            rw [List.append_assoc]; rw [seqE_append_ok outs _ xs ho]; simp [seqE]
          rw [this]
          refine ⟨rfl, fun ys hy => by cases hy⟩
        | ok r =>
          obtain ⟨s, u⟩ := r
          simp only
          have hcnt : (used ++ [true]).count true = used.count true + 1 := by simp
          have h1 : AllV (if (v.sec != used.count true) = true then addDefectAt idx inconsistentNum ks else ks) vs := by
            split
            · exact forall2_addDefectAt h _ _
            · exact h
          have h2 : AllV (if u = true then addDefectAt idx undecodableD
              (if (v.sec != used.count true) = true then addDefectAt idx inconsistentNum ks else ks)
              else (if (v.sec != used.count true) = true then addDefectAt idx inconsistentNum ks else ks)) vs := by
            split
            · exact forall2_addDefectAt h1 _ _
            · exact h1
          have := parts_ref cfg cs vs L _ (used ++ [true]) (outs ++ [.ok (some s, u)]) (xs ++ [(some s, u)])
            h2 hL (by rw [seqE_append_ok outs _ xs ho]; rfl)
          rw [hcnt] at this
          simp only [List.map_append, List.map_cons, List.map_nil] at this
          cases u <;> exact this
    · have hk' : ((v.sec != used.count true) && !v.ext) = true := by
        cases hx : v.ext <;> simp_all
      simp only [hk', ↓reduceIte, hk, Bool.false_eq_true]
      have hcnt : (used ++ [false]).count true = used.count true := by simp
      have := parts_ref cfg cs vs L (addDefectAt idx dupIgnored ks) (used ++ [false]) outs xs
        (forall2_addDefectAt h _ _) hL ho
      rw [hcnt] at this
      exact this

theorem final_ref (cfg : Cfg) (cs : Str) (vs : List (Option PV)) (L : List (Nat × Nat)) (ks : List Tok)
    (h : AllV ks vs) (hL : ∀ q ∈ L, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1) :
    ((partsLoop cfg cs L ks 0 []).2.bind joinParts) =
      (match seqE (L.foldl (refStep cfg cs vs) (ks, [], [])).2.2 with
       | .ok xs => joinParts (xs.map Prod.fst) | .error e => .error e) ∧
    (∀ s, (match seqE (L.foldl (refStep cfg cs vs) (ks, [], [])).2.2 with
       | .ok xs => joinParts (xs.map Prod.fst) | .error e => .error e) = .ok s →
      (partsLoop cfg cs L ks 0 []).1 = (L.foldl (refStep cfg cs vs) (ks, [], [])).1) := by
  have := parts_ref cfg cs vs L ks [] [] [] h hL rfl
  simp only [List.count_nil, List.map_nil] at this
  obtain ⟨h1, h2⟩ := this
  rw [h1]
  constructor
  · cases seqE (L.foldl (refStep cfg cs vs) (ks, [], [])).2.2 <;> rfl
  · intro s hs
    cases hq : seqE (L.foldl (refStep cfg cs vs) (ks, [], [])).2.2 with
    | ok ys => exact h2 ys hq
    | error e => rw [hq] at hs; cases hs

theorem nameValue_ref (cfg : Cfg) (vs : List (Option PV)) (P : List (Nat × Nat)) (ks : List Tok)
    (h : AllV ks vs) (hP : ∀ q ∈ P, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1) :
    (nameValue cfg P ks).2 = (nameRef cfg vs P ks).2 ∧
    (∀ s, (nameRef cfg vs P ks).2 = .ok s → (nameValue cfg P ks).1 = (nameRef cfg vs P ks).1) := by
  unfold nameValue nameRef
  rw [sortParts_eq]
  have hQ : ∀ q ∈ stableSort P, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1 :=
    fun q hq => hP q (List.mem_mergeSort.mp hq)
  generalize stableSort P = Q at hQ ⊢
  match Q, hQ with
  | [], _ =>
    simp [partsLoop, seqE, joinParts, refStep, bind, Except.bind]
  | [q0], hQ =>
    simp only [List.length_cons, List.length_nil, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, gt_iff_lt]
    exact final_ref cfg _ vs [q0] ks h hQ
  | q0 :: (s1, j1) :: rest, hQ =>
    obtain ⟨v0, hv0, -⟩ := hQ q0 (by simp)
    have hp0 := forall2_getD h q0.2 v0 hv0
    have he0 := (view_parts hp0).1
    have hva := viewAt_of hv0
    simp only [List.headD_cons, he0, hva, List.length_cons, List.getD_cons_succ, List.getD_cons_zero]
    cases hx : v0.ext
    · cases s1 with
      | zero =>
        simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, gt_iff_lt, beq_self_eq_true,
          Bool.and_true, ↓reduceIte, show 1 < rest.length + 1 + 1 by omega, decide_true]
        exact final_ref cfg _ vs _ _ (forall2_addDefectAt h _ _)
          (fun q hq => hQ q (List.mem_of_mem_take hq))
      | succ k =>
        simp only [Bool.not_false, Bool.true_and, gt_iff_lt, show 1 < rest.length + 1 + 1 by omega,
          decide_true, ↓reduceIte, Nat.succ_ne_zero, beq_iff_eq, decide_false, Bool.and_false,
          Bool.false_eq_true, Bool.and_self]
        exact final_ref cfg _ vs _ ks h hQ
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact final_ref cfg _ vs _ ks h hQ

theorem nameRef_allV (cfg : Cfg) (vs : List (Option PV)) (P : List (Nat × Nat)) (ks : List Tok)
    (h : AllV ks vs) : AllV (nameRef cfg vs P ks).1 vs := by
  unfold nameRef
  apply refStep_allV
  simp only
  split
  · exact forall2_addDefectAt h _ _
  · exact h

theorem occ_views (vs : List (Option PV)) (n : Str) :
    ∀ q ∈ occ vs n, ∃ v, vs.getD q.2 none = some v ∧ v.sec = q.1 := by
  intro q hq
  simp only [occ, entries, List.mem_map, List.mem_filter, List.mem_filterMap] at hq
  obtain ⟨x, ⟨⟨⟨o, j⟩, hm, hx⟩, -⟩, rfl⟩ := hq
  cases o with
  | none => simp at hx
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at hx
    subst hx
    have := List.mem_zipIdx_iff_getElem?.mp hm
    refine ⟨v, ?_, rfl⟩
    simp only [List.getD_eq_getElem?_getD]
    simp only at this
    rw [this]; rfl

theorem names_ref (cfg : Cfg) (vs : List (Option PV)) : ∀ (ns : List Str) (ks : List Tok)
    (out : List (Str × Str)), AllV ks vs →
    (namesLoop cfg (ns.map (fun n => (n, occ vs n))) ks out).1 = (namesRef cfg vs ns ks out).1 ∧
    (namesLoop cfg (ns.map (fun n => (n, occ vs n))) ks out).2.1 = (namesRef cfg vs ns ks out).2.1 ∧
    ((namesRef cfg vs ns ks out).2.1 = none →
      (namesLoop cfg (ns.map (fun n => (n, occ vs n))) ks out).2.2 = (namesRef cfg vs ns ks out).2.2)
  | [], ks, out, _ => by simp [namesLoop, namesRef]
  | n :: ns, ks, out, h => by
    obtain ⟨e1, e2⟩ := nameValue_ref cfg vs (occ vs n) ks h (occ_views vs n)
    have hall := nameRef_allV cfg vs (occ vs n) ks h
    simp only [List.map_cons, namesLoop, namesRef]
    cases hr : nameRef cfg vs (occ vs n) ks with
    | mk ks2 r =>
      rw [hr] at e1 e2 hall
      cases r with
      | ok v =>
        have hm : nameValue cfg (occ vs n) ks = (ks2, .ok v) :=
          Prod.ext (e2 v rfl) e1
        rw [hm]
        exact names_ref cfg vs ns ks2 _ hall
      | error e =>
        cases hm : nameValue cfg (occ vs n) ks with
        | mk ks1 r1 =>
          rw [hm] at e1
          simp only at e1
          subst e1
          simp

/-! ## The statement -/

/-- `MimeParameters.params` (:755-827) over every parameter list: for every `_ew.decode` and
codec (`cfg`), every `MimeParameters`-like node (any class, type, defects, attributes) whose
elements are, each, an element `params` skips (a type not ending in `parameter`, or such a
type with a first element that is not an 'attribute', :764-767) or a parameter described by
what `params` reads of it (`PView`: an `Attribute` first whose `.value.strip()`
is the name, `section_number`, `extended`, `param_value`), `list(mp.params)` yields what
`paramsRef` gives, raises what it raises, and, when nothing is raised, leaves the defects it
gives on the elements. `paramsRef` follows the comments rather than the loop (:757-761 "the
RFC 2231 pieces can come in any order ... we output them in the order that we first see a
given name"; :776-778 "ignore duplicate parameters, ... use appearance order if there are
duplicate rfc 2231 parts, and ... ignore gaps"):
* names in order of first appearance (`firstNames`), each with its own parameters (`occ`);
* a name's parts in the stable order of their section numbers (`List.mergeSort`);
* the charset of the first part (section 0 when there is one);
* when the first part is not extended and the second also has section 0, only the first is
  read, and the second gets 'duplicate parameter name; duplicate(s) ignored' (:779-783);
* otherwise a part is used iff it is extended or its section number is the number of parts
  used before it; an unused part gets 'duplicate parameter name; duplicate ignored', a used
  one whose number is not that count 'inconsistent RFC2231 parameter numbering';
* a used part's value is its `param_value`, decoded as `MimeParametersSpec` 2 pins when
  extended (with `UndecodableBytesDefect` on a surrogate); the values are joined;
* the first exception (a codec's, `''.join`'s `TypeError` on a `None`) stops the generator
  after the names before it.
Then the same through `parse_mime_parameters` on 3.15.2: 'a*0=x; a*2=y; a*2=z' gives
[('a', 'x')] (a part that is not used does not count: `i += 1` before the `continue` at :796
would give 'xz'), 'a*0=x; a*1=y; a*1=z; a*2=w' gives 'xyw', 'a*2=x; a*0=y; a*1=z' gives
'yzx', 'a=x; a=y; a=z' gives 'x', 'a*0=x; a*0=y; a*1=z' gives 'x', 'a*1=x; a*2=y' gives '',
'a=1; b=2; a*1=3' gives [('a', '13'), ('b', '2')], and '@x' (an `InvalidParameter` whose first
element is the misplaced special '@') and 'a=1; (c)@x' give nothing for it. -/
def MimeParamsAllLists : Prop :=
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ks : List Tok) (ds0 : List Defect)
      (a0 : List (String × AV)) (vs : List (Option PV)), AllV ks vs →
    (mimeParams cfg (.node c0 ty0 ks ds0 a0)).1 = (paramsRef cfg vs ks).1 ∧
    (mimeParams cfg (.node c0 ty0 ks ds0 a0)).2.1 = (paramsRef cfg vs ks).2.1 ∧
    ((paramsRef cfg vs ks).2.1 = none →
      (mimeParams cfg (.node c0 ty0 ks ds0 a0)).2.2 = .node c0 ty0 (paramsRef cfg vs ks).2.2 ds0 a0)) ∧
  paramsOf cfgCaught (S "a*0=x; a*2=y; a*2=z") = some ([(S "a", S "x")], none) ∧
  paramsOf cfgCaught (S "a*0=x; a*1=y; a*1=z; a*2=w") = some ([(S "a", S "xyw")], none) ∧
  paramsOf cfgCaught (S "a*2=x; a*0=y; a*1=z") = some ([(S "a", S "yzx")], none) ∧
  paramsOf cfgCaught (S "a=x; a=y; a=z") = some ([(S "a", S "x")], none) ∧
  paramsOf cfgCaught (S "a*0=x; a*0=y; a*1=z") = some ([(S "a", S "x")], none) ∧
  paramsOf cfgCaught (S "a*1=x; a*2=y") = some ([(S "a", [])], none) ∧
  paramsOf cfgCaught (S "a=1; b=2; a*1=3") = some ([(S "a", S "13"), (S "b", S "2")], none) ∧
  paramsOf cfgCaught (S "@x") = some ([], none) ∧
  paramsOf cfgCaught (S "a=1; (c)@x") = some ([(S "a", S "1")], none)

theorem mimeParamsAllLists_proven : MimeParamsAllLists := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro cfg c0 ty0 ks ds0 a0 vs h
  have := names_ref cfg vs (firstNames ((entries vs).map (·.1))) ks [] h
  unfold mimeParams
  simp only [Tok.kids, groupLoop_ref h]
  exact ⟨this.1, this.2.1, fun hn => by simp only [Tok.setKids]; rw [this.2.2 hn]; rfl⟩

/-! ## `MimeParameters.__str__` -/

/-- `str(parse_mime_parameters(v))`. -/
def strOf (cfg : Cfg) (v : Str) : Option Str :=
  match parseMimeParameters cfg 200 v with
  | .ok mp => (mimeParamsStr cfg mp).toOption
  | .error _ => none

/-- `MimeParameters.__str__` (:829-837) for every parameter list of `MimeParamsAllLists`:
the generator's exception propagates; otherwise each pair `(name, value)` `paramsRef` yields
is written `name=quote_string(value)`, or `name` alone for `''` (:832-835), the pieces joined by
`'; '` (:836), with one leading space, and `''` if that joined text is empty (:837): for no pairs, or for one empty
name without a value, as in `str(parse_mime_parameters('\n \t'))`. On 3.15.2:
`str(parse_mime_parameters('a=1; b=""; c="x y"'))` is ' a="1"; b; c="x y"' and of `''` is `''`. -/
def MimeParamsStrAll : Prop :=
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ks : List Tok) (ds0 : List Defect)
      (a0 : List (String × AV)) (vs : List (Option PV)), AllV ks vs →
    mimeParamsStr cfg (.node c0 ty0 ks ds0 a0) =
      match (paramsRef cfg vs ks).2.1 with
      | some e => .error e
      | none =>
        let ps := (paramsRef cfg vs ks).1.map
          (fun p => if p.2 = [] then p.1 else p.1 ++ [61] ++ quoteString p.2)
        .ok (if (S "; ").intercalate ps = [] then [] else [32] ++ (S "; ").intercalate ps)) ∧
  strOf cfgCaught (S "a=1; b=\"\"; c=\"x y\"") = some (S " a=\"1\"; b; c=\"x y\"") ∧
  strOf cfgCaught [] = some [] ∧ strOf cfgCaught [10, 32, 9] = some []

theorem mimeParamsStrAll_proven : MimeParamsStrAll := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro cfg c0 ty0 ks ds0 a0 vs h
  obtain ⟨h1, h2, -⟩ := mimeParamsAllLists_proven.1 cfg c0 ty0 ks ds0 a0 vs h
  unfold mimeParamsStr
  generalize mimeParams cfg (.node c0 ty0 ks ds0 a0) = m at h1 h2
  obtain ⟨o, e, t⟩ := m
  simp only at h1 h2
  subst h1 h2
  cases (paramsRef cfg vs ks).2.1 with
  | some e => rfl
  | none =>
    simp only [List.intercalate, List.isEmpty_iff]
    rfl

/-! ## `Parameter.param_value` and `Value.stripped_value` -/

/-- `param_value` of `get_parameter(v)`. -/
def pvOf (v : Str) : Option (Option Str) :=
  match getParameter cfgCaught 100 v with
  | .ok (p, _) => (paramValue p).toOption
  | .error _ => none

/-- `(get_value(v)[0].stripped_value, get_value(v)[0].value)`. -/
def svOf (v : Str) : Option (Option (Option Str) × Option Str) :=
  match getValue cfgCaught 100 v with
  | .ok (t, _) => some ((valueStripped t).toOption, t.value.toOption)
  | .error _ => none

/-- `Parameter.param_value` (:699-711) for every list of elements: the inner loops find the
first `value` element among the elements of the parameter's `bare-quoted-string` elements, in
order (:706-710); the outer loop takes the first element that is a `value` (:703-704) or a
`quoted-string` in which the inner loops find one (:705-710), and returns that value's
`stripped_value`; with none, `''` (:711), not `None`. Through `get_parameter` on 3.15.2: 'a=x'
gives 'x' (the top-level `value`), 'a=(c)x' 'x', `a*="utf-8''%41"` '%41' (the quoted extended
value: a `quoted-string` element, :705-710), and 'a' (no value) ''. -/
def ParamValueSpec : Prop :=
  (∀ ks : List Tok, bqsValue ks =
    ((ks.filter (·.ty == "bare-quoted-string")).flatMap Tok.kids).find? (·.ty == "value")) ∧
  (∀ ks : List Tok, paramValueL ks =
    match ks.find? (fun t => t.ty == "value" || (t.ty == "quoted-string" && (bqsValue t.kids).isSome)) with
    | none => .ok (some [])
    | some t => if t.ty == "value" then valueStripped t else valueStripped ((bqsValue t.kids).getD default)) ∧
  pvOf (S "a=x") = some (some (S "x")) ∧
  pvOf (S "a=(c)x") = some (some (S "x")) ∧
  pvOf (S "a*=\"utf-8''%41\"") = some (some (S "%41")) ∧
  pvOf (S "a") = some (some [])

theorem paramValueSpec_proven : ParamValueSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ks
    induction ks with
    | nil => rfl
    | cons b bs ih =>
      unfold bqsValue at ih ⊢
      simp only [List.findSome?_cons, List.filter_cons]
      by_cases hb : (b.ty == "bare-quoted-string") = true
      · simp only [hb, ↓reduceIte, List.flatMap_cons, List.find?_append]
        cases b.kids.find? (·.ty == "value") with
        | some x => rfl
        | none => simpa using ih
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih
  · intro ks
    induction ks with
    | nil => rfl
    | cons t ts ih =>
      simp only [paramValueL, List.find?_cons]
      by_cases hv : (t.ty == "value") = true
      · simp [hv]
      · by_cases hq : (t.ty == "quoted-string") = true
        · cases hb : bqsValue t.kids with
          | some v => simp [hv, hq, hb]
          | none => simp only [hv, hq, hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
              Bool.and_false, Bool.or_false]; exact ih
        · simp only [hv, hq, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]
          exact ih

/-- The types `Value.stripped_value` hands on (:744-745). -/
def wantsStripped (ty : String) : Bool :=
  endsW ty "quoted-string" || endsW ty "attribute" || endsW ty "extended-attribute"

/-- `Value.stripped_value` (:739-747) for every `Value`-like token: with no elements, or only a
`cfws`, `IndexError` (`self[0]`, `self[1]`); otherwise the token it looks at is `self[0]`, or
`self[1]` after a `cfws` `self[0]`. When that token's type ends in neither 'quoted-string',
'attribute' nor 'extended-attribute', the result is `self.value`. Otherwise it is the token's own
`stripped_value`: for a `QuotedString` (or `BareQuotedString`) the `.value` of its first
`bare-quoted-string` element, `None` without one (:266-270); for an `Attribute` the `.value` of
its first element whose type ends in 'attrtext', `None` without one (:723-727); any other class
has no `stripped_value` (`AttributeError`). Through `get_value` on 3.15.2: ' (c) "q"' gives 'q'
where `.value` is ' q' (the leading CFWS is spliced into the quoted string), ' (c) x' gives
'x' where `.value` is ' x', '"a\"b"' gives 'a"b'. -/
def ValueStrippedSpec : Prop :=
  (∀ v : Tok, v.kids = [] → valueStripped v = .error listIndexError) ∧
  (∀ v c : Tok, v.kids = [c] → c.ty = "cfws" → valueStripped v = .error listIndexError) ∧
  (∀ (v t : Tok) (pre rest : List Tok), v.kids = pre ++ t :: rest →
    ((pre = [] ∧ t.ty ≠ "cfws") ∨ (∃ c, pre = [c] ∧ c.ty = "cfws")) →
    (wantsStripped t.ty = false → valueStripped v = some <$> v.value) ∧
    (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
      t = .node c ty ks ds a → wantsStripped ty = true →
      ((c = .quotedString ∨ c = .bareQuotedString) →
        valueStripped v = match ks.find? (·.ty == "bare-quoted-string") with
          | some b => some <$> b.value
          | none => .ok none) ∧
      (c = .attribute →
        valueStripped v = match ks.find? (fun x => endsW x.ty "attrtext") with
          | some x => some <$> x.value
          | none => .ok none) ∧
      (c ≠ .quotedString → c ≠ .bareQuotedString → c ≠ .attribute →
        valueStripped v = .error (attrErr c.name "stripped_value")))) ∧
  svOf (S " (c) \"q\"") = some (some (some (S "q")), some (S " q")) ∧
  svOf (S " (c) x") = some (some (some (S "x")), some (S " x")) ∧
  svOf (S "\"a\\\"b\"") = some (some (some (S "a\"b")), some (S "a\"b"))

theorem valueStrippedSpec_proven : ValueStrippedSpec := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro v hv; simp [valueStripped, hv]; rfl
  · intro v c hv hc; simp [valueStripped, hv, hc]; rfl
  · intro v t pre rest hv hpre
    have hsel : valueStripped v = (if wantsStripped t.ty then leafStripped t else some <$> v.value) := by
      unfold valueStripped wantsStripped
      rcases hpre with ⟨rfl, hc⟩ | ⟨c, rfl, hc⟩
      · simp only [List.nil_append] at hv
        have : (t.ty == "cfws") = false := by simpa using hc
        simp [hv, this, bind, Except.bind, pure, Except.pure]
      · simp only [List.singleton_append] at hv
        simp [hv, hc, bind, Except.bind, pure, Except.pure]
    refine ⟨fun hw => by rw [hsel, hw]; rfl, ?_⟩
    intro c ty ks ds a ht hw
    subst ht
    rw [hsel]
    simp only [Tok.ty, hw, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rintro (rfl | rfl) <;> rfl
    · rintro rfl; rfl
    · intro h1 h2 h3
      cases c <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

/-! ## `ParameterizedHeaderValue.params` -/

/-- `list(parse_content_type_header(v).params)`. -/
def ctParamsOf (v : Str) : Option (List (Str × Str) × Option EExc) :=
  match parseContentTypeHeader cfgCaught 200 v with
  | .ok h => some (headerParams cfgCaught h)
  | .error _ => none

/-- `ParameterizedHeaderValue.params` (:846-851) for every header value: the `params` of its
last `mime-parameters` element (`reversed(self)`), whatever comes before it, and `{}` (nothing)
when it has none. On 3.15.2: `parse_content_type_header('text/plain; a=1; b=2')` gives
[('a', '1'), ('b', '2')], 'text/plain' gives nothing, and
'text/plain; a*0=x; a*2=y; a*2=z' gives [('a', 'x')]. -/
def HeaderParamsSpec : Prop :=
  (∀ (cfg : Cfg) (h mp : Tok) (pre post : List Tok), h.kids = pre ++ mp :: post →
    mp.ty = "mime-parameters" → (∀ t ∈ post, t.ty ≠ "mime-parameters") →
    headerParams cfg h = ((mimeParams cfg mp).1, (mimeParams cfg mp).2.1)) ∧
  (∀ (cfg : Cfg) (h : Tok), (∀ t ∈ h.kids, t.ty ≠ "mime-parameters") → headerParams cfg h = ([], none)) ∧
  ctParamsOf (S "text/plain; a=1; b=2") = some ([(S "a", S "1"), (S "b", S "2")], none) ∧
  ctParamsOf (S "text/plain") = some ([], none) ∧
  ctParamsOf (S "text/plain; a*0=x; a*2=y; a*2=z") = some ([(S "a", S "x")], none)

theorem headerParamsSpec_proven : HeaderParamsSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro cfg h mp pre post hk hm hp
    have hf : (post.reverse ++ mp :: pre.reverse).find? (·.ty == "mime-parameters") = some mp := by
      rw [List.find?_append]
      have : post.reverse.find? (·.ty == "mime-parameters") = none := by
        rw [List.find?_eq_none]; intro t ht; simpa using hp t (List.mem_reverse.mp ht)
      rw [this]; simp [hm]
    unfold headerParams
    rw [hk]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hf ⊢
    rw [hf]
  · intro cfg h hn
    unfold headerParams
    have : h.kids.reverse.find? (·.ty == "mime-parameters") = none := by
      rw [List.find?_eq_none]; intro t ht; simpa using hn t (List.mem_reverse.mp ht)
    rw [this]

end PyLean.TextLibs.Email
