import PyLean.TextLibs.Sm.Init

/-! What ShareableList() gives: a list on a new block, one on a block that is there, or an exception -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The bytes of the block for a sequence: 16 and for each item its place, 8 for its offset, 8 for its format and 1 for its back transform -/
def need (l : List Val) : Nat := 16 + (l.map fun x => place x.v + 17).sum
/-- A value whose type is one of the six -/
def Typed (x : Val) : Prop := tyOf x ≠ none
def Brief (x : Val) : Prop := ∀ n, lenOf x.v = some n → (Bd.num (place x.v : Nat)).length ≤ 7
theorem ty_len {x : Val} : (tyOf x = some .str ∨ tyOf x = some .bytes) ∧ (lenOf x.v).isSome = true ∨ (tyOf x = none ∨ tyOf x = some .int ∨ tyOf x = some .float ∨ tyOf x = some .bool ∨ tyOf x = some .none) ∧ (x.sub = none → lenOf x.v = none) := by
  obtain ⟨v, s⟩ := x
  cases s with
  | some s => exact .inr ⟨.inl rfl, nofun⟩
  | none =>
    cases v with
    | str t => exact .inl ⟨.inl rfl, rfl⟩
    | dict d =>
      by_cases f : (fltOf (.dict d)).isSome = true
      · refine .inr ⟨.inr (.inr (.inl (if_pos f))), fun _ => ?_⟩
        have : bytesIn (.dict d) = none := by
          unfold fltOf at f; split at f
          · next q => split at f
                      · next z => rw [q, z]; rfl
                      · cases f
          · cases f
        show (bytesIn (.dict d)).map List.length = none; rw [this]; rfl
      · by_cases b : (bytesIn (.dict d)).isSome = true
        · refine .inl ⟨.inr ?_, by show ((bytesIn (.dict d)).map List.length).isSome = true; simpa using b⟩
          show (if (fltOf (.dict d)).isSome = true then _ else if (bytesIn (.dict d)).isSome = true then _ else _) = _
          rw [if_neg f, if_pos b]
        · refine .inr ⟨.inl ?_, fun _ => ?_⟩
          · show (if (fltOf (.dict d)).isSome = true then _ else if (bytesIn (.dict d)).isSome = true then _ else _) = _
            rw [if_neg f, if_neg b]
          · show (bytesIn (.dict d)).map List.length = none; simpa using b
    | _ => exact .inr ⟨by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr rfl))), fun _ => rfl⟩
/-- The format for a value with one of the types -/
theorem typed_fmt {x : Val} (h : Typed x) : ∃ f, fmtOf x = .ok f ∧ f.size = place x.v ∧ (Brief x → f.text.length ≤ 8) ∧ (¬Brief x → 8 < f.text.length) := by
  have hs : x.sub = none := by cases q : x.sub with | none => rfl | some s => exact absurd (by unfold tyOf; rw [q]; rfl) h
  rcases ty_len (x := x) with ⟨t, l⟩ | ⟨t, l⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 l
    have p : place x.v = 8 * (n / 8 + 1) := by unfold place; rw [hn]
    refine ⟨.s (8 * (n / 8 + 1)), by unfold fmtOf; rcases t with t | t <;> rw [t, hn] <;> rfl, p.symm, fun b => ?_, fun b => ?_⟩
    · exact short_of (n := place x.v) (fun m q => by cases q; exact p.symm) (b n hn)
    · have : ¬(Bd.num (place x.v : Nat)).length ≤ 7 := fun q => b fun _ _ => q
      rw [p] at this; show 8 < (Bd.num _ ++ cs "s").length; rw [List.length_append]; have e : (cs "s").length = 1 := rfl
      omega
  · have l := l hs
    have p : place x.v = 8 := by unfold place; rw [l]
    have b : Brief x := fun n hn => by rw [l] at hn; cases hn
    rcases t with t | t | t | t | t
    · exact absurd t h
    · exact ⟨.int, by unfold fmtOf; rw [t], p.symm, fun _ => by decide +kernel, fun q => absurd b q⟩
    · exact ⟨.float, by unfold fmtOf; rw [t], p.symm, fun _ => by decide +kernel, fun q => absurd b q⟩
    · exact ⟨.bool, by unfold fmtOf; rw [t], p.symm, fun _ => by decide +kernel, fun q => absurd b q⟩
    · exact ⟨.none, by unfold fmtOf; rw [t], p.symm, fun _ => by decide +kernel, fun q => absurd b q⟩
theorem can_typed {x : Val} (h : Can x) : Typed x ∧ Brief x := by
  unfold Typed Brief
  cases h with
  | int h => exact ⟨nofun, nofun⟩
  | float y => exact ⟨by rw [(flt_ne y).2]; exact nofun, fun n h => by rw [(flt_ne y).1] at h; cases h⟩
  | bool b => exact ⟨nofun, nofun⟩
  | none => exact ⟨nofun, nofun⟩
  | str h s => exact ⟨nofun, fun _ _ => s⟩
  | bytes b s => exact ⟨by rw [ty_bytes]; exact nofun, fun _ _ => s⟩
/-- The formats of a sequence of such values -/
theorem typed_fmts : ∀ {l : List Val}, (∀ x ∈ l, Typed x) → ∃ fs, l.mapM fmtOf = .ok fs ∧ fs.length = l.length ∧ Sm.sizeOf fs = need l ∧ ((∀ x ∈ l, Brief x) → fs.any (fun f => decide (8 < f.text.length)) = false) ∧ ((∃ x ∈ l, ¬Brief x) → fs.any (fun f => decide (8 < f.text.length)) = true)
  | [], _ => ⟨[], rfl, rfl, rfl, fun _ => rfl, fun ⟨_, h, _⟩ => by cases h⟩
  | x :: l, h => by
    obtain ⟨f, h1, h2, h3, h4⟩ := typed_fmt (h x (by simp)); obtain ⟨fs, g1, g2, g3, g4, g5⟩ := typed_fmts (l := l) fun y hy => h y (by simp [hy])
    refine ⟨f :: fs, by rw [List.mapM_cons, h1, g1]; rfl, by simp [g2], ?_, fun b => ?_, fun ⟨y, hy, b⟩ => ?_⟩
    · unfold Sm.sizeOf need at *; simp only [List.length_cons, List.map_cons, List.sum_cons] at *; omega
    · rw [List.any_cons, g4 fun y hy => b y (by simp [hy]), decide_eq_false (by have := h3 (b x (by simp)); omega)]; rfl
    · rw [List.any_cons]
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [decide_eq_true (h4 b)]; rfl
      · rw [g5 ⟨y, hy, b⟩, Bool.or_true]

/-! ### Stores that raise -/
/-- The header of a new block is written before the values are looked at. -/
theorem store_head (fs : List Fmt) {B : Bytes} (vs : List Val) (ks : List Nat) (hB : Sm.sizeOf fs ≤ B.length) (hs : (Sm.sizeOf fs : Int) ≤ 9223372036854775807) :
    ∃ A R : Bytes, A.length = (fs.length + 2) * 8 ∧ (fs.map Fmt.size).sum ≤ R.length ∧ store (some B) fs vs ks = (do
      let b := some (A ++ R)
      let es ← vs.mapM fun x => encoded x.v
      if es.length ≠ fs.length then .error (countX fs.length es.length)
      let b ← fill b ((fs.length + 2) * 8) fs es
      let b ← fill b ((fs.length + 2) * 8 + (0 :: sums 0 fs).getLastD 0) (List.replicate fs.length (.s 8)) (fs.map fun f => bytesV f.text)
      if ks.length ≠ fs.length then .error (countX fs.length ks.length)
      let c ← writeAt b ((fs.length + 2) * 8 + (0 :: sums 0 fs).getLastD 0 + fs.length * 8) ks
      return some c) := by
  let c : List Cell := fs.map fun f => ⟨f, 0, List.replicate f.size 0⟩
  have cf : c.map Cell.f = fs := by show (fs.map _).map _ = _; rw [List.map_map]; exact List.map_id fs
  have fit : ∀ x ∈ c, x.data.length = x.f.size := fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.1 hx; simp
  have cl : c.length = fs.length := by simp [c]
  have dl : (datas c).length = (fs.map Fmt.size).sum := by simp [datas, c, List.length_flatMap, Function.comp_def]
  have e := sums_ends 0 c fit; rw [cf] at e
  unfold Sm.sizeOf at hB hs
  have s1 := fill_ints (A := []) (Z := B.take ((fs.length + 2) * 8)) (R := B.drop ((fs.length + 2) * 8)) (off := 0) ((fs.length : Int) :: ends 0 c) (fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · unfold fits; omega
    · have := ends_range i hi; unfold fits; omega) (by rw [List.length_cons, ends_length, cl]; simp; omega) rfl
  refine ⟨((fs.length : Int) :: ends 0 c).flatMap le8, B.drop ((fs.length + 2) * 8), ?_, by simp; omega, ?_⟩
  · have l : ∀ is : List Int, (is.flatMap le8).length = is.length * 8 := fun r => by induction r with | nil => rfl | cons a r ih => simp [le8_length, ih]; omega
    rw [l, List.length_cons, ends_length, cl]
  · rw [List.take_append_drop, List.nil_append, List.nil_append, show ((fs.length : Int) :: ends 0 c).length = fs.length + 2 by simp [ends_length, cl]] at s1
    unfold store; rw [e]; dsimp only; rw [s1]; rfl
/-- A member that cannot be encoded: the exception of the first such -/
theorem store_enc {fs : List Fmt} {B : Bytes} {a b : List Val} {x : Val} {e : X} (ks) (hB : Sm.sizeOf fs ≤ B.length) (hs : (Sm.sizeOf fs : Int) ≤ 9223372036854775807) (ha : ∀ y ∈ a, ∃ w, encoded y.v = .ok w) (hx : encoded x.v = .error e) :
    store (some B) fs (a ++ x :: b) ks = .error e := by
  obtain ⟨A, R, _, _, h⟩ := store_head fs (a ++ x :: b) ks hB hs
  rw [h, mapM_err (f := fun x : Val => encoded x.v) ha hx]; rfl
/-- One turn too few: nothing is there for the formats. -/
theorem store_once {fs : List Fmt} {B : Bytes} (ks) (hB : Sm.sizeOf fs ≤ B.length) (hs : (Sm.sizeOf fs : Int) ≤ 9223372036854775807) (hf : fs ≠ []) : store (some B) fs [] ks = .error (countX fs.length 0) := by
  obtain ⟨A, R, _, _, h⟩ := store_head fs [] ks hB hs
  have : fs.length ≠ 0 := fun q => hf (List.length_eq_zero_iff.1 q)
  rw [h, List.mapM_nil]; simp only [pure, Except.pure, bind, Except.bind]; rw [if_pos (by simpa using fun q => this q.symm)]; rfl
/-- The first member that does not fit into its format, when all can be encoded -/
theorem store_wide {p : List (Val × Cell × V)} {a : List Val} (hp : Ways a p) {x : Val} {f : Fmt} {fs : List Fmt} {B : Bytes} {b : List Val} {w : V} {e : X} (ks) (hB : Sm.sizeOf ((cellsOf p).map Cell.f ++ f :: fs) ≤ B.length) (hs : (Sm.sizeOf ((cellsOf p).map Cell.f ++ f :: fs) : Int) ≤ 9223372036854775807)
    (hx : encoded x.v = .ok w) (pk : packed f w = .error e) (hb : ∀ y ∈ b, ∃ w, encoded y.v = .ok w) (hl : fs.length = b.length) : store (some B) ((cellsOf p).map Cell.f ++ f :: fs) (a ++ x :: b) ks = .error e := by
  obtain ⟨A, R, ha, hr, h⟩ := store_head _ (a ++ x :: b) ks hB hs
  have en : ∀ l : List Val, (∀ y ∈ l, ∃ w, encoded y.v = .ok w) → ∃ r, (l.mapM fun x => encoded x.v) = .ok r ∧ r.length = l.length := fun l hl => by
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons y l ih => obtain ⟨w, hw⟩ := hl y (by simp); obtain ⟨r, h1, h2⟩ := ih fun z hz => hl z (by simp [hz]); exact ⟨w :: r, by rw [List.mapM_cons, hw, h1]; rfl, by simp [h2]⟩
  obtain ⟨r, r1, r2⟩ := en b hb
  have ap : ((a ++ x :: b).mapM fun x => encoded x.v) = .ok (p.map (·.2.2) ++ w :: r) := by
    have : ∀ q : List (Val × Cell × V), (∀ z ∈ q, Way z.1 z.2.1 z.2.2) → ((q.map (·.1) ++ x :: b).mapM fun x => encoded x.v) = .ok (q.map (·.2.2) ++ w :: r) := fun q hq => by
      induction q with
      | nil => rw [List.map_nil, List.nil_append, List.mapM_cons, hx, r1]; rfl
      | cons z q ih => rw [List.map_cons, List.cons_append, List.mapM_cons, (hq z (by simp)).enc, ih fun y hy => hq y (by simp [hy])]; rfl
    rw [hp.1]; exact this p fun q hq => (hp.2 q hq).1
  have := fill_err (R := []) (fs := fs) (vs := r) pk (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)) A R (((((cellsOf p).map Cell.f ++ f :: fs).length : Int) + 2) * 8) (fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (hp.2 r hr).1.pack) (by
      have e5 : ((p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).flatMap (·.2.2)).length = ((cellsOf p).map fun x => x.f.size).sum := by
        have : ∀ q : List (Val × Cell × V), (∀ z ∈ q, Way z.1 z.2.1 z.2.2) → ((q.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).flatMap (·.2.2)).length = ((q.map (·.2.1)).map fun x => x.f.size).sum := fun q hq => by
          induction q with
          | nil => rfl
          | cons z q ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons]; rw [ih fun y hy => hq y (by simp [hy]), packed_length (hq z (by simp)).pack]
        exact this p fun q hq => (hp.2 q hq).1
      rw [e5]; simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map] at hr; simp only [List.map_map] at hr ⊢
      refine Nat.le_trans ?_ hr; exact Nat.add_le_add (Nat.le_refl _) (Nat.le_add_right _ _)) (by rw [ha]; omega)
  have e6 : (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).map (fun q : Fmt × V × Bytes => q.1) = (cellsOf p).map Cell.f := by simp
  have e7 : (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).map (fun q : Fmt × V × Bytes => q.2.1) = p.map (·.2.2) := by simp
  rw [e6, e7, List.append_nil] at this
  rw [h, ap]; simp only [bind, Except.bind]; rw [if_neg (by simp; omega)]; simp only [pure, Except.pure]; rw [this]

/-! ### The whole constructor -/
/-- An int that needs more than 64 bits -/
def Wide (x : Val) : Prop := ∃ j, x = ⟨.int j, none⟩ ∧ ¬fits j
def Codes (x : Val) : Prop := ∃ w, encoded x.v = .ok w
/-- What `ShareableList(sequence, name=…)` gives. mk is SharedMemory(): asked for a name and, for a new block, its size; the second part of an answer is what it was asked. n is the name that it gets. -/
structure Inits (I : Open → Seq → Option V → Except X SL × Asked) : Prop where
  /-- without a sequence and without a name: the empty list -/
  empty : ∀ mk, I mk .none none = I mk (.many [] false none) none ∧ I mk .none (some .none) = I mk (.many [] false none) none
  /-- the default of name is None -/
  short : ∀ mk q, I mk q none = I mk q (some .none)
  /-- a value that counts as false is an empty sequence, and another one that is no iterable is refused -/
  single : ∀ mk t k nm, I mk (.single t k) nm = if t = true then (.error (typeX (cs "'" ++ (cut200 k ++ cs "' object is not iterable"))), none) else I mk (.many [] false none) nm
  /-- an iterator without members: the empty list -/
  drained : ∀ mk nm, I mk (.many [] true none) nm = I mk (.many [] false none) nm
  made : ∀ mk l nm k B, (∀ x ∈ l, Can x) → (need l : Int) ≤ 9223372036854775807 → mk (nm.getD .none) (some (need l)) = .ok k → k.buf = some B → need l ≤ B.length →
    ∃ s c, I mk (.many l false none) nm = (.ok s, some (nm.getD .none, some (need l))) ∧ s.shm.name = k.name ∧ Holds s c ∧ c.length = l.length ∧ ∀ p ∈ l.zip c, Made p.1 p.2
  /-- the block of another list: the same length, offsets and bytes -/
  attach : ∀ mk nm s c k, nm ≠ .none → Holds s c → mk nm none = .ok k → k.buf = s.shm.buf → I mk .none (some nm) = (.ok { s with shm := k }, some (nm, none))
  lost : ∀ mk nm e, nm ≠ .none → mk nm none = .error e → I mk .none (some nm) = (.error e, some (nm, none))
  /-- the first member of a type that is none of the six; no block is asked for -/
  type : ∀ mk a x b once fin nm, (∀ y ∈ a, Typed y) → ¬Typed x → I mk (.many (a ++ x :: b) once fin) nm = (.error (builtinX "KeyError" ["LookupError"] (tyText x)), none)
  /-- the exception of the iterator -/
  turn : ∀ mk a once e nm, (∀ y ∈ a, Typed y) → I mk (.many a once (some e)) nm = (.error e, none)
  /-- a member whose format would be longer than 8 characters -/
  big : ∀ mk l once nm, (∀ y ∈ l, Typed y) → (∃ x ∈ l, ¬Brief x) → I mk (.many l once none) nm = (.error (builtinX "AssertionError" []), none)
  refused : ∀ mk l once nm e, (∀ y ∈ l, Typed y ∧ Brief y) → mk (nm.getD .none) (some (need l)) = .error e → I mk (.many l once none) nm = (.error e, some (nm.getD .none, some (need l)))
  /-- the block is there by then, and nobody closes or unlinks it -/
  encode : ∀ mk a x b nm k B t e, (∀ y ∈ a ++ x :: b, Typed y ∧ Brief y) → (need (a ++ x :: b) : Int) ≤ 9223372036854775807 → mk (nm.getD .none) (some (need (a ++ x :: b))) = .ok k → k.buf = some B → need (a ++ x :: b) ≤ B.length →
    (∀ y ∈ a, Codes y) → x.v = .str t → utf8 t = .error e → I mk (.many (a ++ x :: b) false none) nm = (.error e, some (nm.getD .none, some (need (a ++ x :: b))))
  wide : ∀ mk a x b nm k B, (∀ y ∈ a ++ x :: b, Typed y ∧ Brief y ∧ Codes y) → (need (a ++ x :: b) : Int) ≤ 9223372036854775807 → mk (nm.getD .none) (some (need (a ++ x :: b))) = .ok k → k.buf = some B → need (a ++ x :: b) ≤ B.length →
    (∀ y ∈ a, Can y) → Wide x → I mk (.many (a ++ x :: b) false none) nm = (.error (structX (cs "'q' format requires -9223372036854775808 <= number <= 9223372036854775807")), some (nm.getD .none, some (need (a ++ x :: b))))
  /-- a generator or another iterator is empty at the third turn -/
  once : ∀ mk l nm k B, l ≠ [] → (∀ y ∈ l, Typed y ∧ Brief y) → (need l : Int) ≤ 9223372036854775807 → mk (nm.getD .none) (some (need l)) = .ok k → k.buf = some B → need l ≤ B.length →
    I mk (.many l true none) nm = (.error (structX (cs "pack_into expected " ++ (Bd.num l.length ++ cs " items for packing (got 0)"))), some (nm.getD .none, some (need l)))

theorem ways_fmts {l p} (h : Ways l p) : l.mapM fmtOf = .ok ((cellsOf p).map Cell.f) := by
  have : ∀ q : List (Val × Cell × V), (∀ z ∈ q, Way z.1 z.2.1 z.2.2) → (q.map (·.1)).mapM fmtOf = .ok ((cellsOf q).map Cell.f) := fun q hq => by
    induction q with
    | nil => rfl
    | cons z q ih => rw [List.map_cons, List.mapM_cons, (hq z (by simp)).fmt, ih fun y hy => hq y (by simp [hy])]; rfl
  rw [h.1]; exact this p fun q hq => (h.2 q hq).1
/-- The part of slInit() behind the formats -/
theorem init_go {mk : Open} {l : List Val} {once fs} {nm : Option V} (h : l.mapM fmtOf = .ok fs) (b : fs.any (fun f => decide (8 < f.text.length)) = false) :
    slInit mk (.many l once none) nm = (match mk (nm.getD .none) (some (sizeOf fs)) with
      | .error e => .error e
      | .ok k => match store k.buf fs (if once = true then [] else l) ((if once = true then [] else l).map codeOf) with | .error e => .error e | .ok b => .ok ⟨fs.length, 0 :: sums 0 fs, { k with buf := b }⟩, some (nm.getD .none, some (sizeOf fs))) := by
  unfold slInit; dsimp only; rw [if_pos (.inr nofun)]; simp only [turned]; rw [h]; dsimp only; rw [if_neg (by rw [b]; decide)]; rfl
theorem utf8_enc {x : Val} {t e} (h : x.v = .str t) (u : utf8 t = .error e) : encoded x.v = .error e := by rw [h]; show (utf8 t).map bytesV = _; rw [u]; rfl
theorem lenL_holds {s c} (h : Holds s c) : lenL s.shm.buf = .ok c.length := by
  obtain ⟨r, e⟩ := h.bytes
  unfold lenL; rw [e, read_at (off := 0) [] (le8 c.length) ((ends 0 c).flatMap le8 ++ (datas c ++ (fmts c ++ (codes c ++ r)))) (by simp [bytesOf, heads]) rfl (le8_length _)]
  dsimp only; rw [de8_le8 h.small.1, if_neg (by omega)]; rfl
theorem chunk (L : List Int) (i : Nat) (h : i < L.length) (f : ∀ x ∈ L, fits x) : de8 (((L.flatMap le8).drop (8 * i)).take 8) = L[i] := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih => cases i with
    | zero => rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [le8_length]; omega), List.take_of_length_le (by rw [le8_length]; omega)]; exact de8_le8 (f a (by simp))
    | succ i => rw [List.flatMap_cons, show 8 * (i + 1) = (le8 a).length + 8 * i by rw [le8_length]; omega, ← List.drop_drop, List.drop_left]; exact ih i (by simpa using h) fun x hx => f x (by simp [hx])
theorem slInit_inits : Inits @slInit := by
  constructor
  · exact fun mk => ⟨rfl, rfl⟩
  · exact fun mk q => rfl
  · intro mk v k nm; unfold slInit; dsimp only; 
    by_cases q : v = true
    · simp only [turned, if_pos q]; rw [if_pos (.inr nofun)]
    · simp only [turned, if_neg q]; rw [if_pos (.inr nofun), if_pos (show nm.getD .none = .none ∨ Seq.many [] ≠ Seq.none from .inr nofun)]
  · intro mk nm; unfold slInit; dsimp only; rw [if_pos (.inr nofun), if_pos (.inr nofun)]; rfl
  · intro mk l nm k B hl hn hk hb hr
    obtain ⟨p, hp⟩ := ways_of hl
    obtain ⟨fs, f1, f2, f3, f4, _⟩ := typed_fmts fun x hx => (can_typed (hl x hx)).1
    have e : fs = (cellsOf p).map Cell.f := by have := ways_fmts hp; rw [f1] at this; cases this; rfl
    have hc : (cellsOf p).length = l.length := by rw [hp.1]; simp
    have dl : ((cellsOf p).length : Int) ≤ need l ∧ ((datas (cellsOf p)).length : Int) ≤ need l := by
      have := sizeOf_eq hp; rw [← e, f3, codes_length] at this; omega
    have sm : fits (cellsOf p).length ∧ fits (datas (cellsOf p)).length := by unfold fits; omega
    have st := store_ok hp (B := B) (by rw [← e, f3]; exact hr) sm
    refine ⟨⟨((cellsOf p).map Cell.f).length, 0 :: sums 0 ((cellsOf p).map Cell.f), { k with buf := some (bytesOf (cellsOf p) (B.drop (sizeOf ((cellsOf p).map Cell.f)))) }⟩, cellsOf p, ?_, rfl, ?_, hc, ?_⟩
    · rw [init_go f1 (f4 fun x hx => (can_typed (hl x hx)).2), f3, hk]; dsimp only; rw [hb, if_neg (by decide), e, st]
    · exact ⟨by simp, by show 0 :: sums 0 _ = _; exact sums_ends 0 _ (ways_fit hp), ⟨_, rfl⟩, fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (hp.2 q hq).1.ok, sm⟩
    · intro q hq; rw [hp.1] at hq
      have : (p.map (·.1)).zip (cellsOf p) = p.map fun z => (z.1, z.2.1) := by rw [List.zip_map']
      rw [this] at hq; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq; exact (hp.2 z hz).2
  · intro mk nm s c k hn h hk hb
    unfold slInit; dsimp only [Option.getD_some]; rw [if_neg (by rintro (q | q); exact hn q; exact q rfl), hk]; dsimp only; rw [hb, lenL_holds h]; dsimp only
    obtain ⟨r, e⟩ := h.bytes
    have l8 : ((ends 0 c).flatMap le8).length = 8 * (c.length + 1) := by have := heads_length c; unfold heads at this; rw [List.length_append, le8_length] at this; omega
    rw [e, read_at (le8 c.length) ((ends 0 c).flatMap le8) (datas c ++ (fmts c ++ (codes c ++ r))) (by simp [bytesOf, heads]) (by rw [le8_length]; rfl) l8]; dsimp only
    have : (List.range (c.length + 1)).map (fun i => de8 ((((ends 0 c).flatMap le8).drop (8 * i)).take 8)) = ends 0 c := by
      apply List.ext_getElem (by simp [ends_length])
      intro i h1 h2; rw [List.getElem_map, List.getElem_range]; exact chunk _ i h2 fun x hx => by have := ends_range x hx; have := h.small.2; unfold fits at *; omega
    rw [this, ← h.len, ← h.offs]
  · intro mk nm e hn hk
    unfold slInit; dsimp only [Option.getD_some]; rw [if_neg (by rintro (q | q); exact hn q; exact q rfl), hk]
  · intro mk a x b once fin nm ha hx
    unfold slInit; dsimp only; rw [if_pos (.inr nofun)]; simp only [turned]
    rw [mapM_err (f := fmtOf) (fun y hy => by obtain ⟨f, q, _⟩ := typed_fmt (ha y hy); exact ⟨f, q⟩) (by unfold fmtOf; rw [Classical.not_not.1 hx])]; rfl
  · intro mk a once e nm ha
    obtain ⟨fs, f1, _⟩ := typed_fmts ha
    unfold slInit; dsimp only; rw [if_pos (.inr nofun)]; simp only [turned]; rw [f1]
  · intro mk l once nm hl hb
    obtain ⟨fs, f1, _, _, _, f5⟩ := typed_fmts hl
    unfold slInit; dsimp only; rw [if_pos (.inr nofun)]; simp only [turned]; rw [f1]; dsimp only; rw [if_pos (f5 hb)]
  · intro mk l once nm e hl hk
    obtain ⟨fs, f1, f2, f3, f4, _⟩ := typed_fmts fun y hy => (hl y hy).1
    rw [init_go f1 (f4 fun y hy => (hl y hy).2), f3, hk]
  · intro mk a x b nm k B t e hl hn hk hb hr ha hx hu
    obtain ⟨fs, f1, f2, f3, f4, _⟩ := typed_fmts fun y hy => (hl y hy).1
    rw [init_go f1 (f4 fun y hy => (hl y hy).2), f3, hk]; dsimp only; rw [hb, if_neg (by decide), store_enc _ (by rw [f3]; exact hr) (by rw [f3]; exact hn) ha (utf8_enc hx hu)]
  · rintro mk a x b nm k B hl hn hk hb hr ha ⟨j, rfl, hj⟩
    obtain ⟨p, hp⟩ := ways_of ha
    obtain ⟨gs, g1, g2, _⟩ := typed_fmts (l := b) fun y hy => (hl y (by simp [hy])).1
    obtain ⟨fs, f1, f2, f3, f4, _⟩ := typed_fmts fun y hy => (hl y hy).1
    have e : fs = (cellsOf p).map Cell.f ++ .int :: gs := by
      have : (a ++ ⟨.int j, none⟩ :: b).mapM fmtOf = .ok ((cellsOf p).map Cell.f ++ .int :: gs) := by rw [List.mapM_append, ways_fmts hp, List.mapM_cons, g1]; rfl
      rw [f1] at this; cases this; rfl
    rw [init_go f1 (f4 fun y hy => (hl y hy).2.1), f3, hk]; dsimp only; rw [hb, if_neg (by decide), e, store_wide hp (x := ⟨.int j, none⟩) (f := .int) (w := .int j) (e := wideX) _ (by rw [← e, f3]; exact hr) (by rw [← e, f3]; exact hn) rfl (if_neg hj) (fun y hy => (hl y (by simp [hy])).2.2) g2]; rfl
  · intro mk l nm k B h0 hl hn hk hb hr
    obtain ⟨fs, f1, f2, f3, f4, _⟩ := typed_fmts fun y hy => (hl y hy).1
    have : fs ≠ [] := fun q => h0 (List.length_eq_zero_iff.1 (by rw [← f2, q]; rfl))
    rw [init_go f1 (f4 fun y hy => (hl y hy).2), f3, hk]; dsimp only; rw [hb, if_pos rfl, store_once _ (by rw [f3]; exact hr) (by rw [f3]; exact hn) this, f2]; rfl

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
