import PyLean.TextLibs.Ta.HeadSpec

/-!
The dictionary of a member, the split of a long name, the blocks of a long name and of pax records.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-! ### `get_info` -/

/-- The thirteen keys have the attributes of these names, mode only its last twelve bits, and the name of a directory (type b'5') gets a `/` at its end if there is none. magic and prefix are not there. -/
def GetInfoSpec {F : Type} (f : TI F → Info) : Prop := ∀ t : TI F, f t =
  ⟨some (if t.type = [53] ∧ t.name.getLast? ≠ some 47 then t.name ++ [47] else t.name), some (t.mode.map (· % 4096)), some (numOf t.uid), some (numOf t.gid), some (.int t.size), some t.mtime, some t.chksum, some (some t.type), some t.linkname, some t.uname, some t.gname, some t.devmajor, some t.devminor, none, none⟩
theorem andI_12 (m : Int) : andI m 0o7777 = m % 4096 := by
  unfold andI; rw [show (0o7777 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e : m.emod 4096 = m % 4096 := rfl
  rw [e]; have := Int.emod_nonneg m (show (4096 : Int) ≠ 0 by decide); have := Int.emod_lt_of_pos m (show (0 : Int) < 4096 by decide)
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem getInfo_spec {F : Type} : GetInfoSpec (F := F) getInfo := by
  rintro ⟨name, mode, uid, gid, size, mtime, ck, ty, ln, un, gn, dj, dn, o, od, px, sp, tf, st, lt⟩
  have m : ∀ m : Int, m % 4096 = andI m 0o7777 := fun m => (andI_12 m).symm
  simp only [m]
  unfold getInfo; dsimp only
  by_cases h : ty = [53] ∧ ¬name.getLast? = some 47
  · rw [if_pos h, if_pos ⟨h.1, h.2⟩]; cases mode <;> rfl
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2⟩]; cases mode <;> rfl

/-! ### `_posix_split_name` -/

/-- The parts before and behind each `/`, from the first `/` to the last -/
def cuts : T → List (T × T)
  | [] => []
  | c :: r => (if c = 47 then [([], r)] else []) ++ (cuts r).map fun p => (c :: p.1, p.2)
theorem mem_cuts : ∀ (s p n : T), (p, n) ∈ cuts s ↔ s = p ++ 47 :: n
  | [], p, n => by simp [cuts]
  | c :: r, p, n => by
    unfold cuts; rw [List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨q, h, e⟩)
      · split at h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; simp_all
        · simp at h
      · cases e; rw [(mem_cuts r q.1 q.2).1 h]; rfl
    · intro h; cases p with
      | nil => simp at h; left; rw [if_pos h.1, h.2]; simp
      | cons a p => simp at h; right; exact ⟨(p, n), (mem_cuts r p n).2 h.2, by rw [h.1]⟩
/-- The first of the pairs with at most 155 bytes in the first and at most 100 in the second part; the second is only encoded if the first is short enough. -/
def firstFit (enc : T → Py B) : List (T × T) → Py (T × T)
  | [] => .error (.valueError "name is too long")
  | (p, n) :: r => match enc p with
    | .error e => .error e
    | .ok b => if 155 < b.length then firstFit enc r else match enc n with
      | .error e => .error e
      | .ok c => if 100 < c.length then firstFit enc r else .ok (p, n)
/-- The name is cut at the first `/` for which both parts are short enough. -/
def SplitSpec (f : Txt → T → T → T → Py (T × T)) : Prop := ∀ W name e r, f W name e r = firstFit (W.enc e r) (cuts name)
theorem split_ne (s : T) : ∃ h t, splitSl s = h :: t := by
  cases s with
  | nil => exact ⟨_, _, rfl⟩
  | cons c r => unfold splitSl; split; exact ⟨_, _, rfl⟩; split <;> exact ⟨_, _, rfl⟩
theorem join_cons (a : T) {l : List T} (h : l ≠ []) : joinSl (a :: l) = a ++ 47 :: joinSl l := by cases l with | nil => exact absurd rfl h | cons b l => rfl
theorem join_push (c : Nat) (h : T) (t : List T) : joinSl ((c :: h) :: t) = c :: joinSl (h :: t) := by cases t <;> rfl
theorem join_split : ∀ s : T, joinSl (splitSl s) = s
  | [] => rfl
  | c :: r => by
    have ih := join_split r; obtain ⟨h, t, e⟩ := split_ne r
    unfold splitSl; split
    · rw [join_cons _ (by rw [e]; simp), ih]; simp_all
    · rw [e] at ih ⊢; dsimp only; rw [join_push, ih]
theorem cuts_eq : ∀ s : T, (List.range' 1 ((splitSl s).length - 1)).map (fun i => (joinSl ((splitSl s).take i), joinSl ((splitSl s).drop i))) = cuts s
  | [] => rfl
  | c :: r => by
    have ih := cuts_eq r; have js := join_split r; obtain ⟨h, t, e⟩ := split_ne r
    unfold splitSl cuts; rw [← ih, e]; rw [e] at js; clear ih
    by_cases hc : c = 47
    · subst hc; simp only [if_true, List.length_cons, Nat.add_sub_cancel]
      rw [show t.length + 1 = t.length + 1 from rfl, List.range'_succ, List.map_cons, List.singleton_append]
      congr 1
      · simp [joinSl, js]
      · rw [show List.range' (1 + 1) t.length = (List.range' 1 t.length).map (1 + ·) by rw [List.map_add_range'], List.map_map, List.map_map]
        apply List.map_congr_left; intro i hi
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := List.mem_range'_1.1 hi; omega⟩
        simp only [Function.comp, Nat.add_comm 1, List.take_succ_cons, List.drop_succ_cons]
        rw [join_cons _ (by simp)]; rfl
    · simp only [hc, if_false, List.nil_append, List.length_cons, Nat.add_sub_cancel, List.map_map]
      apply List.map_congr_left; intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := List.mem_range'_1.1 hi; omega⟩
      simp only [Function.comp, List.take_succ_cons, List.drop_succ_cons]; rw [join_push]
theorem splitGo_eq (enc : T → Py B) (l : List T) : ∀ k i, splitGo enc l k i = firstFit enc ((List.range' i k).map fun i => (joinSl (l.take i), joinSl (l.drop i)))
  | 0, i => rfl
  | k + 1, i => by
    rw [List.range'_succ, List.map_cons]; unfold splitGo firstFit; dsimp only
    rw [← splitGo_eq enc l k (i + 1)]
    cases enc (joinSl (l.take i)) with
    | error e => rfl
    | ok b =>
      show (if _ then _ else _) = if _ then _ else _
      by_cases h : b.length ≤ 155
      · rw [if_pos h, if_neg (by omega)]
        cases enc (joinSl (l.drop i)) with
        | error e => rfl
        | ok c => show (if _ then _ else _) = if _ then _ else _; by_cases h' : c.length ≤ 100
                  · rw [if_pos h', if_neg (by omega)]; rfl
                  · rw [if_neg h', if_pos (by omega)]
      · rw [if_neg h, if_pos (by omega)]
theorem split_spec : SplitSpec posixSplit := by intro W name e r; unfold posixSplit; dsimp only; rw [splitGo_eq, cuts_eq]
/-- What comes back is the name without one `/`, in parts of at most 155 and 100 bytes; and if there is a way to cut the name, and nothing of it is refused by the codec, there is an answer. -/
def SplitLaw (f : Txt → T → T → T → Py (T × T)) : Prop := ∀ (W : Txt) (name e r : T),
  (∀ p n, f W name e r = .ok (p, n) → name = p ++ 47 :: n ∧ ∃ b c, W.enc e r p = .ok b ∧ b.length ≤ 155 ∧ W.enc e r n = .ok c ∧ c.length ≤ 100) ∧
  ((∀ s, ∃ b, W.enc e r s = .ok b) → (∃ p n b c, name = p ++ 47 :: n ∧ W.enc e r p = .ok b ∧ b.length ≤ 155 ∧ W.enc e r n = .ok c ∧ c.length ≤ 100) → ∃ x, f W name e r = .ok x)
theorem fit_ok (enc : T → Py B) : ∀ (l : List (T × T)) {p n : T}, firstFit enc l = .ok (p, n) → (p, n) ∈ l ∧ ∃ b c, enc p = .ok b ∧ b.length ≤ 155 ∧ enc n = .ok c ∧ c.length ≤ 100
  | [], _, _, h => by cases h
  | (a, d) :: r, p, n, h => by
    unfold firstFit at h
    have next : firstFit enc r = .ok (p, n) → (p, n) ∈ (a, d) :: r ∧ ∃ b c, enc p = .ok b ∧ b.length ≤ 155 ∧ enc n = .ok c ∧ c.length ≤ 100 := fun h => (fit_ok enc r h).imp (List.mem_cons_of_mem _) id
    cases e : enc a with
    | error x => rw [e] at h; cases h
    | ok b =>
      rw [e] at h; dsimp only at h; split at h
      · exact next h
      · cases e' : enc d with
        | error x => rw [e'] at h; cases h
        | ok c =>
          rw [e'] at h; dsimp only at h; split at h
          · exact next h
          · cases h; exact ⟨List.mem_cons_self, b, c, e, by omega, e', by omega⟩
theorem fit_some (enc : T → Py B) (h0 : ∀ s, ∃ b, enc s = .ok b) : ∀ (l : List (T × T)) {p n : T} {b c : B}, (p, n) ∈ l → enc p = .ok b → b.length ≤ 155 → enc n = .ok c → c.length ≤ 100 → ∃ x, firstFit enc l = .ok x
  | (a, d) :: r, p, n, b, c, hm, h1, h2, h3, h4 => by
    unfold firstFit; obtain ⟨b', e⟩ := h0 a; obtain ⟨c', e'⟩ := h0 d; rw [e, e']; dsimp only
    rcases List.mem_cons.1 hm with h | h
    · cases h; rw [h1] at e; rw [h3] at e'; cases e; cases e'; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨_, rfl⟩
    · have := fit_some enc h0 r h h1 h2 h3 h4
      split; exact this; split; exact this; exact ⟨_, rfl⟩
theorem split_law : SplitLaw posixSplit := by
  intro W name e r; rw [split_spec]
  exact ⟨fun p n h => (fit_ok _ _ h).imp (mem_cuts _ _ _).1 id, fun h0 ⟨p, n, b, c, h, h1, h2, h3, h4⟩ => fit_some _ h0 _ ((mem_cuts _ _ _).2 h) h1 h2 h3 h4⟩

/-! ### Blocks before a header -/

/-- The name and a byte 0, behind a header with the name ././@LongLink, the type, the length and the magic of GNU, and all else as it is for a key that is missing -/
def LongSpec (f : Txt → T → B → T → T → Py B) : Prop := ∀ W name ty e r, (∀ x, W.enc e r name = .error x → f W name ty e r = .error x) ∧
  ∀ b, W.enc e r name = .ok b → f W name ty e r = (createHeader W ⟨some (cs "././@LongLink"), none, none, none, some (.int (b.length + 1)), none, none, some (some ty), none, none, none, none, none, some [117, 115, 116, 97, 114, 32, 32, 0], none⟩ 0 e r).map (· ++ createPayload (b ++ [0]))
theorem bind_map {x : Py B} {c : B} : (x >>= fun h => (.ok (h ++ c) : Py B)) = x.map (· ++ c) := by cases x <;> rfl
theorem long_spec : LongSpec createGnuLong := by
  intro W name ty e r
  refine ⟨fun x h => by unfold createGnuLong; rw [h]; rfl, fun b h => ?_⟩
  rw [← bind_map]; unfold createGnuLong; rw [h]
  have l : (((b ++ [0]).length : Nat) : Int) = b.length + 1 := by rw [List.length_append]; rfl
  simp only [bind, Except.bind, l]; rfl

/-- `len(str(n))` -/
def digs (n : Nat) : Nat := (dec10 n).length
/-- A record: its own length in base 10, a space, key, =, value, a newline. Of all numbers that would fit it is the least. -/
def IsRecord (k v b : B) : Prop := ∃ n, b = dec10 n ++ 32 :: (k ++ 61 :: (v ++ [10])) ∧ b.length = n ∧ ∀ m, m = k.length + v.length + 3 + digs m → n ≤ m
theorem digs_small {n : Nat} (h : n < 10) : digs n = 1 := by unfold digs dec10; rw [Nat.toDigits_of_lt_base h]; rfl
theorem digs_big {n : Nat} (h : 10 ≤ n) : digs n = digs (n / 10) + 1 := by unfold digs dec10; rw [Nat.toDigits_of_base_le (by decide) h]; simp
theorem digs_le (n : Nat) : 1 ≤ digs n ∧ digs n ≤ n / 2 + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [digs_small h]; omega
    · rw [digs_big (by omega)]; have := ih (n / 10) (by omega); omega
theorem digs_mono (b : Nat) : ∀ a, a ≤ b → digs a ≤ digs b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    by_cases h : a < 10
    · rw [digs_small h]; exact (digs_le b).1
    · rw [digs_big (by omega), digs_big (n := b) (by omega)]; have := ih (b / 10) (by omega) (a / 10) (by omega); omega
theorem lenGo_ok (l : Nat) : ∀ (f p : Nat), p ≤ l + digs p → (∀ m, m = l + digs m → p ≤ m) → 2 * l + 4 ≤ f + p → ∃ n, lenGo l f p = .ok n ∧ ∀ m, m = l + digs m → n ≤ m
  | 0, p, h1, h2, h3 => by have := digs_le p; omega
  | f + 1, p, h1, h2, h3 => by
    unfold lenGo; dsimp only
    by_cases h : l + (dec10 p).length = p
    · rw [if_pos h]; exact ⟨p, rfl, h2⟩
    · rw [if_neg h]
      have hl : (dec10 p).length = digs p := rfl
      rw [hl] at h ⊢
      exact lenGo_ok l f _ (by have := digs_mono (l + digs p) p h1; omega) (fun m hm => by have := digs_mono m p (h2 m hm); omega) (by omega)
theorem lenGo_fix (l : Nat) : ∀ (f p n : Nat), lenGo l f p = .ok n → n = l + digs n
  | f + 1, p, n, h => by
    unfold lenGo at h; dsimp only at h; split at h
    · next e => cases h; exact e.symm
    · exact lenGo_fix l f _ n h
theorem lenGo_start (l : Nat) (hl : 3 ≤ l) : ∃ n, lenGo l (l + 6) 0 = .ok n ∧ n = l + digs n ∧ ∀ m, m = l + digs m → n ≤ m := by
  have e : lenGo l (l + 6) 0 = lenGo l (l + 5) (l + digs 0) := by
    show (if l + (dec10 0).length = 0 then _ else _) = _; rw [if_neg (by omega)]; rfl
  have d0 : digs 0 = 1 := digs_small (by decide)
  obtain ⟨n, h1, h2⟩ := lenGo_ok l (l + 5) (l + digs 0) (by have := digs_mono (l + digs 0) 0 (Nat.zero_le _); omega) (fun m hm => by have := digs_mono m 0 (Nat.zero_le _); omega) (by omega)
  exact ⟨n, by rw [e, h1], lenGo_fix _ _ _ _ h1, h2⟩
theorem record_ok (W : Txt) (bin : Bool) (enc : T) (kv : T × T) {k v : B} (hk : W.enc utf8T strictT kv.1 = .ok k) (hv : (if bin = true then W.enc enc surT kv.2 else W.enc utf8T strictT kv.2) = .ok v) : ∃ b, record W bin enc kv = .ok b ∧ IsRecord k v b := by
  obtain ⟨n, a1, a2, a3⟩ := lenGo_start (k.length + v.length + 3) (by omega)
  refine ⟨dec10 n ++ [32] ++ k ++ [61] ++ v ++ [10], ?_, n, by simp, ?_, a3⟩
  · unfold record; rw [hk]; cases bin <;> (simp only [Bool.false_eq_true, if_false, if_true] at hv; simp only [bind, Except.bind, Bool.false_eq_true, if_false, if_true, hv]; rw [show k.length + v.length + 9 = k.length + v.length + 3 + 6 from rfl, a1]; rfl)
  · have : (dec10 n).length = digs n := rfl
    simp only [List.length_append, List.length_singleton, this]; omega
/-- For each pair of the dictionary, in order, its record, with the key in UTF-8 and the value as `ev` encodes it -/
inductive Records (W : Txt) (ev : T → Py B) : List (T × T) → B → Prop
  | nil : Records W ev [] []
  | cons {k v r b rs ek w} : W.enc utf8T strictT k = .ok ek → ev v = .ok w → IsRecord ek w b → Records W ev r rs → Records W ev ((k, v) :: r) (b ++ rs)
/-- The first key or value, in their order, that is refused, is refused with `x`. -/
inductive Refused (W : Txt) (ev : T → Py B) (x : PyExc) : List (T × T) → Prop
  | key {k v r} : W.enc utf8T strictT k = .error x → Refused W ev x ((k, v) :: r)
  | val {k v r ek} : W.enc utf8T strictT k = .ok ek → ev v = .error x → Refused W ev x ((k, v) :: r)
  | later {k v r ek w} : W.enc utf8T strictT k = .ok ek → ev v = .ok w → Refused W ev x r → Refused W ev x ((k, v) :: r)
/-- If UTF-8 takes all values, the records are those with the values in UTF-8. If the first value that it does not take is refused with a UnicodeEncodeError, a record hdrcharset=BINARY comes first, and all values are encoded in `encoding` with surrogateescape; any other exception goes on. A key or value that is refused then is the exception. In front of the records is a
header with the name ././@PaxHeader, the type, their length and the magic of POSIX; behind them are bytes 0 up to a multiple of 512. -/
def GenericSpec (f : Txt → List (T × T) → B → T → Py B) : Prop := ∀ (W : Txt) (pax : List (T × T)) (ty : B) (enc : T),
  let out := fun recs : B => (createHeader W ⟨some (cs "././@PaxHeader"), none, none, none, some (.int recs.length), none, none, some (some ty), none, none, none, none, none, some [117, 115, 116, 97, 114, 0, 48, 48], none⟩ 0 asciiT replaceT).map (· ++ createPayload recs)
  let good := fun l : List (T × T) => ∀ q ∈ l, ∃ b, W.enc utf8T strictT q.2 = .ok b
  (good pax → (∀ rs, Records W (W.enc utf8T strictT) pax rs → f W pax ty enc = out rs) ∧ ∀ x, Refused W (W.enc utf8T strictT) x pax → f W pax ty enc = .error x) ∧
  ∀ l q r x, pax = l ++ q :: r → good l → W.enc utf8T strictT q.2 = .error x →
    if x.className = "UnicodeEncodeError" then (∀ rs, Records W (W.enc enc surT) pax rs → f W pax ty enc = out (cs "21 hdrcharset=BINARY\n" ++ rs)) ∧ ∀ y, Refused W (W.enc enc surT) y pax → f W pax ty enc = .error y
    else f W pax ty enc = .error x
theorem isRecord_unique {k v b b' : B} (h : IsRecord k v b) (h' : IsRecord k v b') : b = b' := by
  obtain ⟨n, e, l, m⟩ := h; obtain ⟨n', e', l', m'⟩ := h'
  have f : n = k.length + v.length + 3 + digs n := by rw [← l]; conv => lhs; rw [e]
                                                      unfold digs; simp only [List.length_append, List.length_cons, List.length_nil, l]; omega
  have f' : n' = k.length + v.length + 3 + digs n' := by rw [← l']; conv => lhs; rw [e']
                                                         unfold digs; simp only [List.length_append, List.length_cons, List.length_nil, l']; omega
  have := m n' f'; have := m' n f; have : n = n' := by omega
  rw [e, e', this]
theorem recs_ok (W : Txt) (bin : Bool) (enc : T) {ev : T → Py B} (hev : ev = if bin = true then W.enc enc surT else W.enc utf8T strictT) {pax : List (T × T)} {rs : B} (h : Records W ev pax rs) : ∀ acc, recordsGo W bin enc pax acc = .ok (acc ++ rs) := by
  induction h with
  | nil => intro acc; simp [recordsGo]
  | @cons k v r b rs ek w h1 h2 h3 _ ih =>
    intro acc; obtain ⟨b', e, i⟩ := record_ok W bin enc (k, v) h1 (v := w) (by rw [← h2, hev]; cases bin <;> rfl)
    unfold recordsGo; rw [e, isRecord_unique i h3]; show recordsGo W bin enc r (acc ++ b) = _; rw [ih, List.append_assoc]
theorem recs_err (W : Txt) (bin : Bool) (enc : T) {ev : T → Py B} (hev : ev = if bin = true then W.enc enc surT else W.enc utf8T strictT) {pax : List (T × T)} {x : PyExc} (h : Refused W ev x pax) : ∀ acc, recordsGo W bin enc pax acc = .error x := by
  induction h with
  | key h1 => intro acc; unfold recordsGo record; dsimp only; rw [h1]; rfl
  | val h1 h2 => intro acc; unfold recordsGo record; dsimp only; rw [h1]; subst hev; cases bin <;> (simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢; simp only [bind, Except.bind, h2])
  | @later k v r ek w h1 h2 _ ih =>
    intro acc; obtain ⟨b', e, i⟩ := record_ok W bin enc (k, v) h1 (v := w) (by rw [← h2, hev]; cases bin <;> rfl)
    unfold recordsGo; rw [e]; exact ih _
theorem need_good (W : Txt) : ∀ l r : List (T × T), (∀ q ∈ l, ∃ b, W.enc utf8T strictT q.2 = .ok b) → needBinary W (l ++ r) = needBinary W r
  | [], r, _ => rfl
  | q :: l, r, h => by
    obtain ⟨b, e⟩ := h q List.mem_cons_self
    show needBinary W ((q.1, q.2) :: (l ++ r)) = _
    have : needBinary W ((q.1, q.2) :: (l ++ r)) = needBinary W (l ++ r) := by conv => lhs; unfold needBinary; rw [e]
    rw [this]; exact need_good W l r fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem generic_spec : GenericSpec createPaxGeneric := by
  intro W pax ty enc; dsimp only
  have tail : ∀ (bin : Bool) (rs : B), needBinary W pax = .ok bin → recordsGo W bin enc pax (if bin = true then cs "21 hdrcharset=BINARY\n" else []) = .ok rs → createPaxGeneric W pax ty enc =
      (createHeader W ⟨some (cs "././@PaxHeader"), none, none, none, some (.int rs.length), none, none, some (some ty), none, none, none, none, none, some [117, 115, 116, 97, 114, 0, 48, 48], none⟩ 0 asciiT replaceT).map (· ++ createPayload rs) := fun bin rs h1 h2 => by
    rw [← bind_map]; unfold createPaxGeneric; simp only [bind, Except.bind, h1, h2]; rfl
  have bad : ∀ (bin : Bool) x, needBinary W pax = .ok bin → recordsGo W bin enc pax (if bin = true then cs "21 hdrcharset=BINARY\n" else []) = .error x → createPaxGeneric W pax ty enc = .error x := fun bin x h1 h2 => by
    unfold createPaxGeneric; simp only [bind, Except.bind, h1, h2]
  refine ⟨fun hg => ?_, fun l q r x hp hl hx => ?_⟩
  · have hn : needBinary W pax = .ok false := by have := need_good W pax [] hg; rw [List.append_nil] at this; exact this
    refine ⟨fun rs h => ?_, fun x h => ?_⟩
    · exact tail false rs hn (by rw [recs_ok W false enc rfl h]; rfl)
    · exact bad false x hn (recs_err W false enc rfl h _)
  · have hn : needBinary W pax = if x.className = "UnicodeEncodeError" then .ok true else .error x := by
      rw [hp, need_good W l _ hl]; show needBinary W ((q.1, q.2) :: r) = _; unfold needBinary; rw [hx]; simp only [isUEE, beq_iff_eq]
    split
    · next c =>
      rw [if_pos c] at hn
      refine ⟨fun rs h => ?_, fun x h => ?_⟩
      · exact tail true _ hn (recs_ok W true enc rfl h _)
      · exact bad true x hn (recs_err W true enc rfl h _)
    · next c => rw [if_neg c] at hn; unfold createPaxGeneric; rw [hn]; rfl
def GlobalSpec (f : Txt → List (T × T) → Py B) : Prop := ∀ W pax, f W pax = createPaxGeneric W pax (cs "g") (cs "utf-8")
theorem global_spec : GlobalSpec createPaxGlobal := fun _ _ => rfl
end PyLean.TextLibs.Ta
