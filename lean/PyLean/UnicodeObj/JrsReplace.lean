import PyLean.UnicodeObj.JrsModel
import PyLean.UnicodeObj.ConcatFillProps
import PyLean.StrSearch.Replace

/-!
`str.replace` and `PyUnicode_Replace` against the documented reading: the first `count`
non-overlapping occurrences of `old`, left to right (all of them for a negative `count`), replaced
by `new`; an empty `old` matches before every character and at the end. The kind of a new result
is the canonical kind of its characters (`unicode_adjust_maxchar` is what makes it so when `old`
was the widest part), and the argument itself comes back when nothing is replaced.
-/

namespace PyLean.UnicodeObj.Jrs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab
open PyLean.StrSearch (splitN findL countN rounds Occ findL_eq_none findL_eq_some splitN_noocc
  not_occ_of_long splitN_ne_nil intercalate_cons_ne intercalate_splitN length_intercalate_splitN
  splitN_mc splitN_count stringlibCount_rounds countN_length replaceLoop_eq replaceInplace_eq
  replaceChars_eq replaceChars_prefix splitN_succ_some stringlibFind_some_or optOff findChar_eq
  optIdx countN_succ_some)

/-! ## The documented reading -/

/-- The pieces an empty `old` cuts `s` into with `m` replacements: before the first character, between
the first `m - 1` characters, and the rest. -/
def splitEmpty : Nat → Str → List Str
  | 0, s => [s]
  | m + 1, s => [] :: ((s.take m).map (fun c => [c]) ++ [s.drop m])

/-- The pieces `s` is cut into by the first `m` occurrences of `old`. -/
def repPieces (old s : Str) (m : Nat) : List Str :=
  if old = [] then splitEmpty m s else splitN old m s

/-- What `replace(self, str1, str2, maxcount)` returns, read from the docs: `new` joins the
pieces; nothing replaced (no occurrence, `count = 0`, `old` and `new` the same object, or both
empty) returns the argument itself (`unicode_result_unchanged`: an exact copy for a subclass
instance); a result longer than `PY_SSIZE_T_MAX / kind` raises `OverflowError` when the lengths of
`old` and `new` differ; `''` is the empty singleton; otherwise a new string of the canonical kind of
its characters, which `PyUnicode_New` (sized for `self` and `new`) may refuse with `MemoryError`. -/
def replaceDoc (sid : Nat) (stp : String) (s : Str) (id1 : Nat) (s1 : Str) (id2 : Nat) (s2 : Str)
    (maxcount : Int) (mallocOk : Bool) : Py TRes :=
  let ps := repPieces s1 s (rounds maxcount s)
  let t := s2.intercalate ps
  if id1 = id2 ∨ ps.length = 1 ∨ (s1 = [] ∧ s2 = []) then resultUnchanged sid stp s mallocOk
  else if s1.length ≠ s2.length ∧
      (t.length : Int) > ssizeMax / (max (canonicalKind s).width (canonicalKind s2).width : Nat) then
    .error replaceOverflow
  else if t = [] then .ok .empty
  else do
    let _ ← newObj t.length (max (maxCharValue s) (maxCharValue s2)) mallocOk
    return .fresh (canonicalKind t) t

/-! ## Characters and classes -/

theorem mcv_eq (s : Str) : maxCharValue s = capNeed (maxCharOf s) := by
  rw [need_eq]; unfold maxCharValue canonicalKind; cases kindOfMax (maxCharOf s) <;> rfl

theorem le_maxCharOf {s : Str} {x : Nat} (h : x ∈ s) : x ≤ maxCharOf s := foldl_max_mem s 0 x h

theorem maxCharOf_le {s : Str} {m : Nat} (h : ∀ x ∈ s, x ≤ m) : maxCharOf s ≤ m :=
  foldl_max_le s 0 m (Nat.zero_le _) h

theorem need_ge (m : Nat) : 127 ≤ capNeed m := by rcases need_value m with h | h | h | h <;> omega

theorem need_le (m : Nat) : capNeed m ≤ 0x10ffff := by rcases need_value m with h | h | h | h <;> omega

theorem mem_icl (sep : Str) (y : Nat) : ∀ ps : List Str,
    y ∈ sep.intercalate ps ↔ (∃ p ∈ ps, y ∈ p) ∨ (2 ≤ ps.length ∧ y ∈ sep)
  | [] => by simp
  | [p] => by simp
  | p :: q :: r => by
    rw [List.intercalate_cons_cons, List.mem_append, List.mem_append, mem_icl sep y (q :: r)]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl ⟨p, by simp, h⟩
      · exact Or.inr ⟨by simp, h⟩
      · rcases h with ⟨p', hp', hy⟩ | ⟨_, hy⟩
        · exact Or.inl ⟨p', List.mem_cons_of_mem _ hp', hy⟩
        · exact Or.inr ⟨by simp, hy⟩
    · rintro (⟨p', hp', hy⟩ | ⟨_, hy⟩)
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · exact Or.inl (Or.inl hy)
        · exact Or.inr (Or.inl ⟨p', hp', hy⟩)
      · exact Or.inl (Or.inr hy)

/-- `PyUnicode_New` refuses no size for a narrower class that it accepted for a wider one. -/
theorem pyUnicodeNew_mono {n a b : Nat} (hab : a ≤ b) (hb : b ≤ 0x10ffff)
    (h : pyUnicodeNew n b = .ok ()) : pyUnicodeNew n a = .ok () := by
  unfold pyUnicodeNew at h ⊢
  by_cases hn : (n : Int) = 0
  · simp [hn]
  simp only [hn, ↓reduceIte] at h ⊢
  unfold newSizes at h ⊢
  have hU : maxUnicode = 0x10ffff := rfl
  simp only [asciiStructSize, compactStructSize, ssizeMax, hU] at h ⊢
  repeat' split at h
  all_goals (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals first | rfl | (exfalso; omega) | (cases h) | skip
  all_goals simp_all <;> omega

/-! ## `unicode_adjust_maxchar` and the kind of the result -/

/-- What the final step of `replace` (:10810-10814) gives, for a result `t` whose characters come
from `self` and `new`, contains `new` when it is not empty, and keeps every character of `self`
that is not in `old`: the canonical kind of `t`. -/
theorem finish_kind (s s1 s2 t : Str) (mallocOk : Bool) (k : Kind) (ht : t ≠ [])
    (hchk : ¬ maxCharValue s < maxCharValue s1)
    (hA : ∀ x ∈ t, x ∈ s ∨ x ∈ s2) (hB : ∀ x ∈ s2, x ∈ t) (hC : ∀ x ∈ s, x ∈ t ∨ x ∈ s1)
    (hk : newObj t.length (max (maxCharValue s) (maxCharValue s2)) mallocOk = .ok k) :
    (if decide (maxCharValue s2 < maxCharValue s1 ∧ maxCharValue s = maxCharValue s1) then do
        let k' ← adjustMaxchar k t mallocOk
        return TRes.fresh k' t
      else (.ok (TRes.fresh k t) : Py TRes)) = .ok (.fresh (canonicalKind t) t) := by
  rw [mcv_eq, mcv_eq, mcv_eq] at *
  generalize ha : maxCharOf s = a at *
  generalize hb : maxCharOf s1 = b at *
  generalize hc : maxCharOf s2 = c at *
  have hd : canonicalKind t = kindOfMax (capNeed (maxCharOf t)) := by
    unfold canonicalKind; rw [kind_need]
  rw [hd]
  generalize hdd : maxCharOf t = d
  -- the bounds
  have hdac : d ≤ max a c := by
    rw [← hdd]; apply maxCharOf_le
    intro x hx
    rcases hA x hx with h | h
    · have := le_maxCharOf h; rw [ha] at this; omega
    · have := le_maxCharOf h; rw [hc] at this; omega
  have hcd : capNeed c ≤ capNeed d := by
    by_cases h2 : s2 = []
    · subst h2
      have : c = 0 := by rw [← hc]; rfl
      subst this
      have : capNeed 0 = 127 := by decide
      have := need_ge d; omega
    · apply need_mono
      rw [← hc, ← hdd]; apply maxCharOf_le
      intro x hx; exact le_maxCharOf (hB x hx)
  have hadb : a ≤ max d b := by
    rw [← ha]; apply maxCharOf_le
    intro x hx
    rcases hC x hx with h | h
    · have := le_maxCharOf h; rw [hdd] at this; omega
    · have := le_maxCharOf h; rw [hb] at this; omega
  have nd := need_mono hdac
  rw [capNeed_max] at nd
  have na := need_mono hadb
  rw [capNeed_max] at na
  -- the new object
  have hsz : t.length ≠ 0 := by simpa using ht
  have hk' : k = kindOfMax (max (capNeed a) (capNeed c)) := by
    unfold newObj at hk
    cases hp : pyUnicodeNew t.length (max (capNeed a) (capNeed c)) with
    | error e => rw [hp] at hk; cases hk
    | ok u =>
      rw [hp] at hk
      cases mallocOk <;> simp [hsz, newKind, bind, Except.bind, pure, Except.pure] at hk
      exact hk.symm
  have hmal : mallocOk = true := by
    unfold newObj at hk
    cases hp : pyUnicodeNew t.length (max (capNeed a) (capNeed c)) with
    | error e => rw [hp] at hk; cases hk
    | ok u =>
      rw [hp] at hk
      cases mallocOk
      · simp [hsz, bind, Except.bind] at hk
      · rfl
  have hpn : pyUnicodeNew t.length (max (capNeed a) (capNeed c)) = .ok () := by
    unfold newObj at hk
    cases hp : pyUnicodeNew t.length (max (capNeed a) (capNeed c)) with
    | error e => rw [hp] at hk; cases hk
    | ok u => rfl
  have va := need_value a
  have vb := need_value b
  have vc := need_value c
  have vd := need_value d
  by_cases hm : capNeed c < capNeed b ∧ capNeed a = capNeed b
  · rw [if_pos (by simpa using hm)]
    -- `unicode_adjust_maxchar`
    have hadj : adjustMaxchar k t mallocOk = .ok (kindOfMax (capNeed d)) := by
      unfold adjustMaxchar
      rw [hk', ← hdd]
      have hnew : newObj t.length (capNeed (maxCharOf t)) mallocOk =
          .ok (kindOfMax (capNeed (maxCharOf t))) := by
        unfold newObj
        rw [pyUnicodeNew_mono (a := capNeed (maxCharOf t)) (by rw [hdd]; omega) (by
          have := need_le a; have := need_le c; omega) hpn]
        simp [hmal, newKind, hsz, bind, Except.bind, pure, Except.pure]
      rw [hdd] at hnew ⊢
      have hmax : max (capNeed a) (capNeed c) = capNeed a := by have := need_ge c; omega
      rw [hmax]
      have hcb := need_ge c
      have hda : capNeed d ≤ capNeed a := by omega
      rcases va with h1 | h1 | h1 | h1 <;> rcases vd with h3 | h3 | h3 | h3 <;>
        rw [h1] at hda ⊢ <;> rw [h3] at hda hnew ⊢ <;>
        first | omega | (simp [kindOfMax, Kind.width, hnew]) | skip
    rw [hadj]
    rfl
  · rw [if_neg (by simpa using hm)]
    have hda : capNeed a ≤ capNeed d := by
      by_cases hac : capNeed a ≤ capNeed c
      · omega
      · have : capNeed b < capNeed a := by omega
        omega
    have : max (capNeed a) (capNeed c) = capNeed d := by omega
    rw [hk', this]

/-! ## The pieces -/

theorem icl_nil_left : ∀ ps : List Str, ([] : Str).intercalate ps = ps.flatten
  | [] => rfl
  | [p] => by simp
  | p :: q :: r => by rw [List.intercalate_cons_cons, icl_nil_left (q :: r)]; simp

theorem splitEmpty_join (m : Nat) (s : Str) : ([] : Str).intercalate (splitEmpty m s) = s := by
  cases m with
  | zero => simp [splitEmpty]
  | succ m =>
    have key : ∀ l : Str, (l.map (fun c => [c])).flatten = l := by
      intro l; induction l <;> simp_all
    rw [icl_nil_left]
    simp only [splitEmpty, List.flatten_cons, List.flatten_append, List.nil_append, key]
    simp

theorem splitEmpty_length (m : Nat) (s : Str) (hm : 1 ≤ m) : 2 ≤ (splitEmpty m s).length := by
  cases m with
  | zero => omega
  | succ m => simp [splitEmpty]

theorem splitEmpty_sat (s : Str) : ∀ m, s.length + 1 ≤ m → splitEmpty m s = splitEmpty (s.length + 1) s := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    simp only [splitEmpty]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]

theorem interleave_eq (new : Str) : ∀ (n : Nat) (s : Str), n ≤ s.length + 1 →
    StrSearch.interleave new n s = new.intercalate (splitEmpty n s) := by
  intro n
  induction n with
  | zero => intro s _; simp [StrSearch.interleave, splitEmpty]
  | succ n ih =>
    intro s hn
    by_cases h0 : n = 0
    · subst h0; simp [StrSearch.interleave, splitEmpty]
    · obtain ⟨c, cs, rfl⟩ : ∃ c cs, s = c :: cs := by
        cases s with
        | nil => simp at hn; omega
        | cons c cs => exact ⟨c, cs, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h := ih cs (by simp at hn; omega)
      simp only [StrSearch.interleave, Nat.add_one_ne_zero, ↓reduceIte, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero] at h ⊢
      rw [h]
      simp only [splitEmpty, List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.cons_append]
      rw [intercalate_cons_ne (by simp), intercalate_cons_ne (by simp), intercalate_cons_ne (by simp)]
      simp

theorem replFirst_eq (u1 u2 : Nat) : ∀ (l : List Nat) (n : Nat),
    replFirst u1 u2 n l = StrSearch.replaceChars u1 u2 n l := by
  intro l
  induction l with
  | nil => intro n; cases n <;> rfl
  | cons x xs ih =>
    intro n
    cases n with
    | zero => simp [replFirst, StrSearch.replaceChars_le]
    | succ k =>
      simp only [replFirst, StrSearch.replaceChars]
      by_cases hx : x = u1
      · simp only [hx, ↓reduceIte, true_and, show ((k + 1 : Nat) : Int) > 0 by omega]
        rw [ih]; congr 2; omega
      · simp [hx, ih]

/-! ## The theorem for `replace` -/

theorem kind_cap {M : Nat} (h : M ≤ 0x10ffff) : M ≤ (kindOfMax M).maxChar := by
  unfold kindOfMax; repeat' split
  all_goals simp only [Kind.maxChar]; omega

theorem need_self {m : Nat} (h : m ≤ 0x10ffff) : m ≤ capNeed m := by
  unfold capNeed kindOfMax; repeat' split
  all_goals simp only [capOf]; omega

/-- Every character of a valid string fits a kind chosen for a class at least its own. -/
theorem fits_kind {s : Str} (hv : Str.Valid s) {M : Nat} (hM : maxCharValue s ≤ M) (hM' : M ≤ 0x10ffff) :
    ∀ c ∈ s, c ≤ (kindOfMax M).maxChar := by
  intro c hc
  have h1 := le_maxCharOf hc
  have h2 := need_self (maxCharOf_le_valid hv)
  rw [← mcv_eq] at h2
  have := kind_cap hM'
  omega

/-- `newObj` of a non-empty size: the kind for `maxchar`. -/
theorem newObj_kind {n m : Nat} {mallocOk : Bool} {k : Kind} (hn : n ≠ 0)
    (h : newObj n m mallocOk = .ok k) : k = kindOfMax m := by
  unfold newObj at h
  cases hp : pyUnicodeNew n m with
  | error e => rw [hp] at h; cases h
  | ok u =>
    rw [hp] at h
    cases mallocOk <;> simp [hn, newKind, bind, Except.bind, pure, Except.pure] at h
    exact h.symm

theorem repPieces_ne (old s : Str) (m : Nat) (h : old ≠ []) : repPieces old s m = splitN old m s := by
  simp [repPieces, h]

/-- `self` is `old` between the pieces. -/
theorem repPieces_join (old s : Str) (m : Nat) : old.intercalate (repPieces old s m) = s := by
  unfold repPieces
  split
  · next h => subst h; exact splitEmpty_join m s
  · next h => exact intercalate_splitN h m s

/-- The facts about where the characters of the result come from. -/
theorem pieces_mem (s s1 s2 : Str) (ps : List Str) (hj : s1.intercalate ps = s) (h2 : 2 ≤ ps.length) :
    (∀ x ∈ s2.intercalate ps, x ∈ s ∨ x ∈ s2) ∧ (∀ x ∈ s2, x ∈ s2.intercalate ps) ∧
    (∀ x ∈ s, x ∈ s2.intercalate ps ∨ x ∈ s1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases (mem_icl s2 x ps).1 hx with ⟨p, hp, hxp⟩ | ⟨_, hxs⟩
    · left; rw [← hj]; exact (mem_icl s1 x ps).2 (Or.inl ⟨p, hp, hxp⟩)
    · right; exact hxs
  · intro x hx; exact (mem_icl s2 x ps).2 (Or.inr ⟨h2, hx⟩)
  · intro x hx
    rw [← hj] at hx
    rcases (mem_icl s1 x ps).1 hx with ⟨p, hp, hxp⟩ | ⟨_, hxs⟩
    · left; exact (mem_icl s2 x ps).2 (Or.inl ⟨p, hp, hxp⟩)
    · right; exact hxs

theorem mcv_mono {s p : Str} (sub : ∀ x ∈ p, x ∈ s) : maxCharValue p ≤ maxCharValue s := by
  rw [mcv_eq, mcv_eq]; apply need_mono; apply maxCharOf_le
  intro x hx; exact le_maxCharOf (sub x hx)

theorem mcv_noocc {s p : Str} (h : maxCharValue s < maxCharValue p) : ∀ j, ¬ Occ s p j := by
  intro j ho
  have := mcv_mono (s := s) (p := p) (fun x hx => ho.mem hx)
  omega

theorem mcv_ge (s : Str) : 127 ≤ maxCharValue s := by rw [mcv_eq]; exact need_ge _

theorem mcv_nil : maxCharValue ([] : Str) = 127 := by decide

theorem interleave_length (new : Str) : ∀ (n : Nat) (s : Str), n ≤ s.length + 1 →
    (StrSearch.interleave new n s).length = s.length + n * new.length := by
  intro n
  induction n with
  | zero => intro s _; simp [StrSearch.interleave]
  | succ n ih =>
    intro s hn
    by_cases h0 : n = 0
    · subst h0; simp [StrSearch.interleave] <;> omega
    · obtain ⟨c, cs, rfl⟩ : ∃ c cs, s = c :: cs := by
        cases s with
        | nil => simp at hn; omega
        | cons c cs => exact ⟨c, cs, rfl⟩
      have h := ih cs (by simp at hn; omega)
      simp only [StrSearch.interleave, h0, ↓reduceIte, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.length_append, List.length_nil, h,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem splitEmpty_len (m : Nat) (s : Str) (hm : 1 ≤ m) :
    (splitEmpty m s).length = min m (s.length + 1) + 1 := by
  cases m with
  | zero => omega
  | succ m => simp [splitEmpty] <;> omega

/-- `replace` (:10576-10853) is the documented reading, for every `self`, `old`, `new` and
`maxcount`, under the type invariants: valid strings, `len(self) < PY_SSIZE_T_MAX`, and one
identity holds one value. -/
theorem replaceU_doc (sid : Nat) (stp : String) (s : Str) (id1 : Nat) (s1 : Str) (id2 : Nat) (s2 : Str)
    (maxcount : Int) (mallocOk : Bool) (hs : (s.length : Int) < ssizeMax)
    (hv : Str.Valid s) (hv1 : Str.Valid s1) (hv2 : Str.Valid s2) :
    replaceU sid stp s id1 s1 id2 s2 maxcount mallocOk =
      replaceDoc sid stp s id1 s1 id2 s2 maxcount mallocOk := by
  have hMpos : (0 : Int) < ssizeMax := by unfold ssizeMax; omega
  unfold replaceU
  -- pieces that leave `self` whole
  have single : repPieces s1 s (rounds maxcount s) = [s] →
      replaceDoc sid stp s id1 s1 id2 s2 maxcount mallocOk = resultUnchanged sid stp s mallocOk := by
    intro h; simp [replaceDoc, h]
  have noocc : s1 ≠ [] → (∀ j, ¬ Occ s s1 j) → repPieces s1 s (rounds maxcount s) = [s] := by
    intro hp h; rw [repPieces_ne _ _ _ hp, splitN_noocc h]
  by_cases hl : s.length < s1.length
  · simp only [hl, ↓reduceIte]
    have hp : s1 ≠ [] := by intro h; subst h; simp at hl
    rw [single (noocc hp (not_occ_of_long hl))]
  simp only [hl, ↓reduceIte]
  generalize hmc : (if maxcount < 0 then ssizeMax else maxcount) = mc
  by_cases h0 : mc = 0
  · simp only [h0, ↓reduceIte]
    have : maxcount = 0 := by rw [← hmc] at h0; split at h0 <;> omega
    subst this
    rw [single (by simp [rounds, repPieces, splitEmpty, splitN])]
  simp only [h0, ↓reduceIte]
  have hmpos : 0 < mc := by rw [← hmc]; split <;> omega
  by_cases hid : id1 = id2
  · simp only [hid, ↓reduceIte]; simp [replaceDoc]
  simp only [hid, ↓reduceIte]
  by_cases hmax : maxCharValue s < maxCharValue s1
  · simp only [hmax, ↓reduceIte]
    have hp : s1 ≠ [] := by
      intro h; subst h; rw [mcv_nil] at hmax; have := mcv_ge s; omega
    rw [single (noocc hp (mcv_noocc hmax))]
  simp only [hmax, ↓reduceIte]
  -- the rounds, with `mc`
  have hround : ∀ hp : s1 ≠ [], splitN s1 mc.toNat s = splitN s1 (rounds maxcount s) s := by
    intro hp; rw [← hmc]; exact splitN_mc hp s hs maxcount
  -- the documented side once something is replaced
  have M_le : max (maxCharValue s) (maxCharValue s2) ≤ 0x10ffff := by
    rw [mcv_eq, mcv_eq]; have := need_le (maxCharOf s); have := need_le (maxCharOf s2); omega
  have docB : ∀ (ps : List Str), repPieces s1 s (rounds maxcount s) = ps → 2 ≤ ps.length →
      ¬ (s1 = [] ∧ s2 = []) →
      replaceDoc sid stp s id1 s1 id2 s2 maxcount mallocOk =
        (if s1.length ≠ s2.length ∧ ((s2.intercalate ps).length : Int) >
            ssizeMax / (max (canonicalKind s).width (canonicalKind s2).width : Nat) then
          .error replaceOverflow
        else if s2.intercalate ps = [] then .ok .empty
        else do
          let _ ← newObj (s2.intercalate ps).length (max (maxCharValue s) (maxCharValue s2)) mallocOk
          return .fresh (canonicalKind (s2.intercalate ps)) (s2.intercalate ps)) := by
    intro ps hps h2 hne
    simp only [replaceDoc, hps, hid, false_or, show ps.length ≠ 1 by omega, hne, ↓reduceIte]
  -- the build step: a new object of `M` and the final kind
  have build : ∀ (ps : List Str) (k : Kind), repPieces s1 s (rounds maxcount s) = ps → 2 ≤ ps.length →
      newObj (s2.intercalate ps).length (max (maxCharValue s) (maxCharValue s2)) mallocOk = .ok k →
      s2.intercalate ps ≠ [] →
      (if decide (maxCharValue s2 < maxCharValue s1 ∧ maxCharValue s = maxCharValue s1) then do
          let k' ← adjustMaxchar k (s2.intercalate ps) mallocOk
          return TRes.fresh k' (s2.intercalate ps)
        else (.ok (TRes.fresh k (s2.intercalate ps)) : Py TRes)) =
        .ok (.fresh (canonicalKind (s2.intercalate ps)) (s2.intercalate ps)) := by
    intro ps k hps h2 hk hne
    obtain ⟨hA, hB, hC⟩ := pieces_mem s s1 s2 ps (by rw [← hps]; exact repPieces_join s1 s _) h2
    exact finish_kind s s1 s2 _ mallocOk k hne hmax hA hB hC hk
  by_cases heq : s1.length = s2.length
  · simp only [heq, ↓reduceIte]
    by_cases hz : s2.length = 0
    · simp only [hz, ↓reduceIte]
      have e1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e2 : s2 = [] := List.eq_nil_of_length_eq_zero hz
      simp [replaceDoc, e1, e2]
    simp only [hz, ↓reduceIte]
    have hp : s1 ≠ [] := by intro h; subst h; simp at heq; omega
    by_cases h1 : s2.length = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨u1, rfl⟩ : ∃ c, s1 = [c] := by
        match s1, (show s1.length = 1 by omega) with
        | [c], _ => exact ⟨c, rfl⟩
      obtain ⟨u2, rfl⟩ : ∃ d, s2 = [d] := by
        match s2, h1 with
        | [d], _ => exact ⟨d, rfl⟩
      simp only [List.getD_cons_zero, findChar_eq, ↓reduceIte]
      cases hf : findL [u1] s with
      | none =>
        simp only [optIdx, show (-1 : Int) < 0 by omega, ↓reduceIte]
        rw [single (noocc hp (findL_eq_none.mp hf))]
      | some q =>
        simp only [optIdx, show ¬ ((q : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
        have hq := StrSearch.findL_some_le hf
        simp only [List.length_singleton] at hq
        obtain ⟨m', hm'⟩ : ∃ m', rounds maxcount s = m' + 1 := ⟨rounds maxcount s - 1, by
          unfold rounds; split <;> omega⟩
        have hps : repPieces [u1] s (rounds maxcount s) = splitN [u1] (rounds maxcount s) s :=
          repPieces_ne _ _ _ (by simp)
        have h2 : 2 ≤ (splitN [u1] (rounds maxcount s) s).length := by
          rw [hm', splitN_succ_some hf]; simp; exact List.length_pos_iff.mpr (splitN_ne_nil _ _ _)
        have hlen : ([u2].intercalate (splitN [u1] (rounds maxcount s) s)).length = s.length :=
          StrSearch.length_split_join [u2] (by simp) _ s rfl
        have hne : [u2].intercalate (splitN [u1] (rounds maxcount s) s) ≠ [] := by
          intro h; rw [h] at hlen; simp at hlen; omega
        rw [docB _ hps h2 (by simp), if_neg (by simp), if_neg hne, hlen]
        cases hk : newObj s.length (max (maxCharValue s) (maxCharValue [u2])) mallocOk with
        | error e => rfl
        | ok k =>
          simp only [bind, Except.bind]
          have hkk := newObj_kind (show s.length ≠ 0 by omega) hk
          have fit := fits_kind hv (Nat.le_max_left _ _) M_le
          rw [← hkk] at fit
          have hu1 : u1 < 2 ^ (8 * k.width) := by
            have : u1 ≤ k.maxChar := by
              rw [hkk]
              exact fits_kind hv1 (by omega) M_le u1 (by simp)
            exact Nat.lt_of_le_of_lt this (maxChar_lt k)
          have hu2 : u2 < 2 ^ (8 * k.width) := by
            have : u2 ≤ k.maxChar := by
              rw [hkk]; exact fits_kind hv2 (Nat.le_max_right _ _) M_le u2 (by simp)
            exact Nat.lt_of_le_of_lt this (maxChar_lt k)
          have hU : replace1charInplace k (copyUnits k s) q u1 u2 mc =
              [u2].intercalate (splitN [u1] (rounds maxcount s) s) := by
            rw [copyUnits_id k s fit, replace1charExact_proven k s q u1 u2 mc (by omega) (by omega) hu1 hu2,
              replFirst_eq]
            have hsq : s.drop q = u1 :: s.drop (q + 1) := by
              have ho := (findL_eq_some.mp hf).1
              obtain ⟨hk', hc⟩ := StrSearch.occ_single.mp ho
              rw [List.drop_eq_getElem_cons hk', hc]
            have := replaceChars_prefix u1 u2 mc s q hf
            rw [hsq] at this
            simp only [StrSearch.replaceChars, true_and, show mc > 0 from hmpos, ↓reduceIte] at this
            have e : (((mc - 1).toNat : Nat) : Int) = mc - 1 := by omega
            rw [e, this, replaceChars_eq, hround (by simp)]
          rw [hU]
          exact build _ k hps h2 (by rw [hlen]; exact hk) hne
    · simp only [h1, ↓reduceIte]
      rw [stringlibFind_some_or (by omega)]
      cases hf : findL s1 s with
      | none =>
        simp only [optOff, show (-1 : Int) < 0 by omega, ↓reduceIte]
        rw [single (noocc hp (findL_eq_none.mp hf))]
      | some i =>
        simp only [optOff, Int.zero_add, show ¬ ((i : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
        obtain ⟨m', hm'⟩ : ∃ m', mc.toNat = m' + 1 := ⟨mc.toNat - 1, by omega⟩
        have hps : repPieces s1 s (rounds maxcount s) = splitN s1 mc.toNat s := by
          rw [repPieces_ne _ _ _ hp, hround hp]
        have h2 : 2 ≤ (splitN s1 mc.toNat s).length := by
          rw [hm', splitN_succ_some hf]; simp; exact List.length_pos_iff.mpr (splitN_ne_nil _ _ _)
        have hlen : (s2.intercalate (splitN s1 mc.toNat s)).length = s.length :=
          StrSearch.length_split_join s2 hp _ s heq
        have hne : s2.intercalate (splitN s1 mc.toNat s) ≠ [] := by
          intro h; rw [h] at hlen; have := StrSearch.findL_some_le hf; simp at hlen; omega
        have hU : s.take i ++ s2 ++ StrSearch.replaceInplace s1 s2 (mc - 1) (s.drop (i + s2.length)) =
            s2.intercalate (splitN s1 mc.toNat s) := by
          rw [hm', splitN_succ_some hf, intercalate_cons_ne (splitN_ne_nil _ _ _),
            replaceInplace_eq s2 hp, show (mc - 1).toNat = m' by omega, List.append_assoc, heq]
          simp
        rw [docB _ hps h2 (by simp [hp]), if_neg (by simp [heq]), if_neg hne, hlen, hU]
        cases hk : newObj s.length (max (maxCharValue s) (maxCharValue s2)) mallocOk with
        | error e => rfl
        | ok k =>
          simp only [bind, Except.bind]
          exact build _ k hps h2 (by rw [hlen]; exact hk) hne
  · simp only [heq, ↓reduceIte]
    have chain : ∀ (N : Nat) (ps : List Str) (U : Str), repPieces s1 s (rounds maxcount s) = ps →
        ps.length = N + 1 → 1 ≤ N →
        ((s2.intercalate ps).length : Int) = s.length + N * ((s2.length : Int) - s1.length) →
        U = s2.intercalate ps →
        (if s1.length < s2.length ∧ ((s2.length : Int) - s1.length) > (ssizeMax - s.length) / N then
          (.error replaceOverflow : Py TRes)
        else if (s.length : Int) + N * ((s2.length : Int) - s1.length) = 0 then .ok .empty
        else if (s.length : Int) + N * ((s2.length : Int) - s1.length) >
            ssizeMax / max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int) then
          .error replaceOverflow
        else do
          let k ← newObj ((s.length : Int) + N * ((s2.length : Int) - s1.length)).toNat
            (max (maxCharValue s) (maxCharValue s2)) mallocOk
          if decide (maxCharValue s2 < maxCharValue s1 ∧ maxCharValue s = maxCharValue s1) = true then do
            let k' ← adjustMaxchar k U mallocOk
            pure (TRes.fresh k' U)
          else pure (TRes.fresh k U)) = replaceDoc sid stp s id1 s1 id2 s2 maxcount mallocOk := by
      intro N ps U hps hlen hN hl2 hU
      subst hU
      have hne : ¬ (s1 = [] ∧ s2 = []) := by
        rintro ⟨rfl, rfl⟩; simp at heq
      rw [docB ps hps (by omega) hne]
      have hcast : ((max (canonicalKind s).width (canonicalKind s2).width : Nat) : Int) =
          max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int) := by omega
      rw [hcast]
      have hrk : (1 : Int) ≤ max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int) := by
        have : 1 ≤ (canonicalKind s).width := by cases canonicalKind s <;> simp [Kind.width]
        omega
      have hdiv : ssizeMax / max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int) ≤ ssizeMax :=
        Int.ediv_le_self _ (by omega)
      have hdivnn : 0 ≤ ssizeMax / max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int) :=
        Int.ediv_nonneg (by omega) (by omega)
      have hNpos : (0 : Int) < N := by omega
      by_cases hc1 : s1.length < s2.length ∧ ((s2.length : Int) - s1.length) > (ssizeMax - s.length) / N
      · rw [if_pos hc1]
        have h2 := (StrSearch.ovf_iff hNpos).mp hc1.2
        rw [Int.mul_comm] at h2
        rw [if_pos ⟨heq, by omega⟩]
      rw [if_neg hc1]
      have hsmall : (s.length : Int) + N * ((s2.length : Int) - s1.length) ≤ ssizeMax := by
        by_cases hlt : s1.length < s2.length
        · have h3 : ¬ ((ssizeMax - s.length) / N < (s2.length : Int) - s1.length) := fun h => hc1 ⟨hlt, h⟩
          rw [Int.ediv_lt_iff_lt_mul hNpos, Int.mul_comm] at h3
          omega
        · have : (N : Int) * ((s2.length : Int) - s1.length) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      rw [← hl2]
      by_cases hz : ((s2.intercalate ps).length : Int) = 0
      · rw [if_pos hz]
        have ht : s2.intercalate ps = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [if_neg (by omega), if_pos ht]
      rw [if_neg hz]
      have ht : s2.intercalate ps ≠ [] := by intro h; rw [h] at hz; simp at hz
      by_cases hbig : ((s2.intercalate ps).length : Int) >
          ssizeMax / max ((canonicalKind s).width : Int) ((canonicalKind s2).width : Int)
      · rw [if_pos hbig, if_pos ⟨heq, hbig⟩]
      rw [if_neg hbig, if_neg (fun h => hbig h.2), if_neg ht, Int.toNat_natCast]
      cases hk : newObj (s2.intercalate ps).length (max (maxCharValue s) (maxCharValue s2)) mallocOk with
      | error e => rfl
      | ok k =>
        simp only [bind, Except.bind]
        exact build ps k hps (by omega) hk ht
    by_cases hp : s1 = []
    · subst hp
      have hcnt : StrSearch.stringlibCount s s.length [] mc = (min mc.toNat (s.length + 1) : Nat) := by
        unfold StrSearch.stringlibCount
        simp only [show ¬ ((s.length : Int) < 0) by omega, ↓reduceIte, List.length_nil]
        split <;> omega
      rw [hcnt]
      generalize hN : min mc.toNat (s.length + 1) = N
      have hN1 : 1 ≤ N := by omega
      have hNle : N ≤ s.length + 1 := by omega
      simp only [show ¬ ((N : Int) = 0) by omega, ↓reduceIte, List.length_nil, Nat.lt_irrefl,
        Int.toNat_natCast, show ¬ (0 < 0) by omega]
      have hps : repPieces [] s (rounds maxcount s) = splitEmpty N s := by
        simp only [repPieces, ↓reduceIte]
        unfold rounds
        split
        · next hneg =>
          have : mc = ssizeMax := by rw [← hmc]; simp [hneg]
          have : N = s.length + 1 := by omega
          rw [this]
        · next hneg =>
          have : mc = maxcount := by rw [← hmc]; simp [hneg]
          by_cases hle : maxcount.toNat ≤ s.length + 1
          · have : N = maxcount.toNat := by omega
            rw [this]
          · rw [splitEmpty_sat s _ (by omega), splitEmpty_sat s N (by omega)]
      have hpl : (splitEmpty N s).length = N + 1 := by rw [splitEmpty_len N s hN1]; omega
      have hil := interleave_eq s2 N s hNle
      have hlen := interleave_length s2 N s hNle
      apply chain N _ _ hps hpl hN1 (by rw [← hil, hlen]; simp) hil
    · have hpos : 0 < s1.length := List.length_pos_iff.mpr hp
      rw [stringlibCount_rounds hp hmpos]
      have hps : repPieces s1 s (rounds maxcount s) = splitN s1 mc.toNat s := by
        rw [repPieces_ne _ _ _ hp, hround hp]
      have hcl := countN_length (p := s1) mc.toNat s
      have hlen := length_intercalate_splitN s2 hp mc.toNat s
      generalize hN : countN s1 mc.toNat s = N at hcl hlen
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Int.natCast_zero, ↓reduceIte]
        rw [single (by rw [hps]; match hq : splitN s1 mc.toNat s, hcl with | [x], _ => (
          have := intercalate_splitN hp mc.toNat s; rw [hq] at this; simp at this; rw [this]))]
      simp only [show ¬ ((N : Int) = 0) by omega, ↓reduceIte, hpos, Int.toNat_natCast]
      apply chain N _ _ hps hcl (by omega) hlen
      rw [replaceLoop_eq s2 hp, ← hN, splitN_count hp]

/-! ## The rows -/

/-- A method argument that is a `str` holds a valid string. -/
def MArg.Valid : MArg → Prop
  | .str _ _ t => Str.Valid t
  | _ => True

/-- A C-API argument that is a `str` holds a valid string. -/
def CObj.Valid : CmpApi.CObj → Prop
  | .str _ _ t => Str.Valid t
  | _ => True

/-- The documented outcome of `str.replace(old, new[, count])`. -/
def unicodeReplaceDoc (sid : Nat) (stp : String) (s : Str) (old new : MArg) (count : Option Arg)
    (mallocOk : Bool) : Py TRes :=
  match old, new with
  | .str i1 _ t1, .str i2 _ t2 =>
    match (match count with | Option.none => (.ok (-1) : Py Int) | some a => argSsizeObj a) with
    | .error e => .error e
    | .ok c => replaceDoc sid stp s i1 t1 i2 t2 c mallocOk
  | .str .., b => .error (badArgument "replace" "argument 2" b)
  | a, _ => .error (badArgument "replace" "argument 1" a)

/-- `str.replace(old, new, count=-1)` (`unicode_replace_impl`, :12642-12648, with its clinic
wrapper, clinic/unicodeobject.c.h:934-1006), for every `self`, every pair of arguments and every
`count`: a non-`str` `old`, then `new`, is `TypeError('replace() argument N must be str, not T')`;
`count` goes through `__index__` (whose exception, or a non-int, is raised) and must fit
`Py_ssize_t` (else `OverflowError`); then `replaceDoc`: the first `count` non-overlapping
occurrences of `old` (all for a negative `count`; an empty `old` matches before each character and
at the end) are replaced by `new`; when nothing is replaced (no occurrence, `count = 0`, `old` and
`new` one object, both empty) an exact `self` comes back itself and a subclass instance as an
exact copy; otherwise `OverflowError('replace string is too long')` when the lengths differ and the
result exceeds `PY_SSIZE_T_MAX` over the wider kind of `self` and `new`, the empty singleton for
`''`, else a new string stored in the canonical kind of its characters (`MemoryError` if
`PyUnicode_New` refuses).

Hypotheses: type invariants only (valid strings, `len(self) < PY_SSIZE_T_MAX`). Wrong functions this
rejects (each checked on 3.15.2 by the `jrs_replace` difftest): keeping the kind chosen before
`unicode_adjust_maxchar` (`'é'.replace('é', 'a')` is ASCII), dropping the identity shortcut
(`s.replace(x, x) is s` when `x` occurs), returning a subclass instance itself
(`type(S('a').replace('x', 'y')) is str`), replacing every empty match whatever the count
(`'abc'.replace('', '-', 2) == '-a-bc'`), and reading `count = 0` as "all" (it is `s` itself). -/
def UnicodeReplaceExact : Prop :=
  ∀ (sid : Nat) (stp : String) (s : Str) (old new : MArg) (count : Option Arg) (mallocOk : Bool),
    (s.length : Int) < ssizeMax → Str.Valid s → old.Valid → new.Valid →
    unicodeReplace sid stp s old new count mallocOk = unicodeReplaceDoc sid stp s old new count mallocOk

theorem unicodeReplaceExact_proven : UnicodeReplaceExact := by
  intro sid stp s old new count mallocOk hs hv ho hn
  cases old with
  | none => rfl
  | other tp => rfl
  | str i1 tp1 t1 =>
    cases new with
    | none => rfl
    | other tp => rfl
    | str i2 tp2 t2 =>
      simp only [unicodeReplace, unicodeReplaceDoc, bind, Except.bind, pure, Except.pure]
      cases count with
      | none => exact replaceU_doc sid stp s i1 t1 i2 t2 _ mallocOk hs hv ho hn
      | some a =>
        simp only []
        cases h : argSsizeObj a with
        | error e => rfl
        | ok c => exact replaceU_doc sid stp s i1 t1 i2 t2 _ mallocOk hs hv ho hn

/-- The documented outcome of `PyUnicode_Replace`. -/
def pyUnicodeReplaceDoc (str substr replstr : CmpApi.CObj) (maxcount : Int) (mallocOk : Bool) :
    Py TRes :=
  match str, substr, replstr with
  | .str sid stp s, .str i1 _ t1, .str i2 _ t2 => replaceDoc sid stp s i1 t1 i2 t2 maxcount mallocOk
  | .other _ _ fq, _, _ => .error (.typeError s!"must be str, not {fq}")
  | .str .., .other _ _ fq, _ => .error (.typeError s!"must be str, not {fq}")
  | .str .., .str .., .other _ _ fq => .error (.typeError s!"must be str, not {fq}")

/-- `PyUnicode_Replace(str, substr, replstr, maxcount)` (:12614-12624), for every three objects and
every `Py_ssize_t`: the first object that is not a `str` (in argument order) raises
`TypeError('must be str, not T')` with its fully qualified type name (`ensure_unicode`); otherwise
`replaceDoc`, as for `str.replace` (`maxcount` is taken as it is: negative means all). A `str`
subclass instance is accepted for every argument and comes back as an exact copy when nothing is
replaced. Hypotheses: type invariants only. Wrong functions this rejects (difftest `jrs_capi_replace`):
checking `replstr` before `substr` (`PyUnicode_Replace('a', 1, b'x', -1)` names `int`), the
`tp_name` instead of `%T` (a `__main__` class), `PyUnicode_FromObject`'s message
(`Can't convert ...`), and the wrong functions of `UnicodeReplaceExact`. -/
def PyUnicodeReplaceExact : Prop :=
  ∀ (str substr replstr : CmpApi.CObj) (maxcount : Int) (mallocOk : Bool),
    (∀ sid stp s, str = .str sid stp s → (s.length : Int) < ssizeMax) →
    str.Valid → substr.Valid → replstr.Valid →
    pyUnicodeReplace str substr replstr maxcount mallocOk =
      pyUnicodeReplaceDoc str substr replstr maxcount mallocOk

theorem pyUnicodeReplaceExact_proven : PyUnicodeReplaceExact := by
  intro a b c n mallocOk hs ha hb hc
  cases a with
  | other i tp fq => rfl
  | str sid stp s =>
    cases b with
    | other i tp fq => rfl
    | str i1 tp1 t1 =>
      cases c with
      | other i tp fq => rfl
      | str i2 tp2 t2 =>
        simp only [pyUnicodeReplace, pyUnicodeReplaceDoc, ensureUnicodeC, bind, Except.bind]
        exact replaceU_doc sid stp s i1 t1 i2 t2 n mallocOk (hs sid stp s rfl) ha hb hc

end PyLean.UnicodeObj.Jrs
