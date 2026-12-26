import PyLean.JsonMod.EncObjGen
import PyLean.JsonMod.EncObjTape

/-!
The statements of `EncObjSpec.lean` and `EncObjGen.lean` leave no choice: `x_unique` says that a function that satisfies one is
the mirror, on every input and in every world. So a wrong function is rejected by running it next to the mirror in the world of
`EncObjTape.lean`; here are at least three for each row, most of them ones that an earlier statement let through.
-/

namespace PyLean.JsonMod.EncObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops)

section
variable {σ α β : Type}

theorem then_det {τ : Type} {r : Py α × τ} {R R' : Py β × τ} {k k' : α → τ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hr : r with ⟨e | a, s⟩
  · exact (h.1 e s hr).trans (h'.1 e s hr).symm
  · exact hk a s (h.2 a s hr) (h'.2 a s hr)

/-- Two outcomes of a choice on a `Bool`. -/
theorem bool_det {P Q P' Q' : Prop} {C : Prop} (b : Bool) (h : (b = true → P) ∧ (b = false → Q))
    (h' : (b = true → P') ∧ (b = false → Q')) (h1 : P → P' → C) (h2 : Q → Q' → C) : C := by
  cases b
  · exact h2 (h.2 rfl) (h'.2 rfl)
  · exact h1 (h.1 rfl) (h'.1 rfl)

theorem unpack_det {W : World σ} {v : Obj} {s : σ} {r r' : Py (Obj × Obj) × σ} (h : UnpackIs W v s r) (h' : UnpackIs W v s r') :
    r = r' := by
  cases hi : W.iterable v with
  | false => exact (h.1 hi).trans (h'.1 hi).symm
  | true =>
    refine then_det (h.2 hi) (h'.2 hi) fun _ _ a b => then_det a b fun x _ a b => ?_
    cases x with
    | none => exact (a.1 rfl).trans (b.1 rfl).symm
    | some x =>
      refine then_det (a.2 x rfl) (b.2 x rfl) fun y _ a b => ?_
      cases y with
      | none => exact (a.1 rfl).trans (b.1 rfl).symm
      | some y =>
        refine then_det (a.2 y rfl) (b.2 y rfl) fun z _ a b => ?_
        cases z with
        | none => exact (a.1 rfl).trans (b.1 rfl).symm
        | some z => exact (a.2 (by simp)).trans (b.2 (by simp)).symm

theorem init_unique {f : {σ : Type} → World σ → Obj → Opts → EM σ Unit} (h : InitIs f) (W : World σ) (self : Obj) (a : Opts)
    (s : σ) : f W self a s = initE W self a s := by
  refine then_det (h σ W self a s) (initBody_proven σ W self a s) fun _ _ x y => then_det x y fun _ _ x y => then_det x y
    fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ s x y => ?_
  have last : ∀ {R R' : Py Unit × σ} {s : σ},
      ((a.default = none' → R = (.ok (), s)) ∧ (a.default ≠ none' → R = W.setattr self "default" a.default s)) →
      ((a.default = none' → R' = (.ok (), s)) ∧ (a.default ≠ none' → R' = W.setattr self "default" a.default s)) → R = R' := by
    intro R R' s x y
    by_cases hd : a.default = none'
    · exact (x.1 hd).trans (y.1 hd).symm
    · exact (x.2 hd).trans (y.2 hd).symm
  by_cases h1 : a.separators = none'
  · by_cases h2 : a.indent = none'
    · exact last (x.2.2 h1 h2) (y.2.2 h1 h2)
    · exact then_det (x.2.1 h1 h2) (y.2.1 h1 h2) fun _ _ x y => last x y
  · obtain ⟨q, q1, q2⟩ := x.1 h1
    obtain ⟨q', q1', q2'⟩ := y.1 h1
    obtain rfl := unpack_det q1 q1'
    exact then_det q2 q2' fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => last x y

theorem className_det {W : World σ} {o : Obj} {s : σ} {r r' : Py String × σ} (h : ClassNameIs W o s r) (h' : ClassNameIs W o s r') :
    r = r' := then_det h h' fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

theorem default_unique {f : {σ : Type} → World σ → Obj → EM σ Obj} (h : DefaultIs f) (W : World σ) (o : Obj) (s : σ) :
    f W o s = defaultE W o s := by
  obtain ⟨q, q1, q2⟩ := h σ W o s
  obtain ⟨q', q1', q2'⟩ := defaultBody_proven σ W o s
  obtain rfl := className_det q1 q1'
  exact then_det q2 q2' fun _ _ a b => a.trans b.symm

theorem join_det {W : World σ} : ∀ {l : List Obj} {r r' : Py Obj}, JoinIs W l r → JoinIs W l r' → r = r' := by
  intro l r r' h h'
  have split : (∃ (i : Nat) (o : Obj), l[i]? = some o ∧ (¬∀ x, o = .ref x → W.isStr x = true) ∧
      ∀ (j : Nat) (a : Obj), j < i → l[j]? = some a → ∀ x, a = .ref x → W.isStr x = true) ∨
      ∀ o ∈ l, ∀ x, o = .ref x → W.isStr x = true := by
    clear h h'
    induction l with
    | nil => right; simp
    | cons a l ih =>
      by_cases ha : ∀ x, a = .ref x → W.isStr x = true
      · rcases ih with ⟨i, o, h1, h2, h3⟩ | ih
        · left
          refine ⟨i + 1, o, by simpa using h1, h2, fun j b hj hb => ?_⟩
          cases j with
          | zero => simp at hb; subst hb; exact ha
          | succ j => exact h3 j b (by omega) (by simpa using hb)
        · right
          intro o ho
          rcases List.mem_cons.1 ho with rfl | ho
          · exact ha
          · exact ih o ho
      · exact .inl ⟨0, a, by simp, ha, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
  rcases split with ⟨i, o, h1, h2, h3⟩ | hall
  · exact (h.1 i o h1 h2 h3).trans (h'.1 i o h1 h2 h3).symm
  · by_cases hr : ∃ x, Obj.ref x ∈ l
    · exact ((h.2 hall).2 hr).trans ((h'.2 hall).2 hr).symm
    · have : ∃ ts : List String, l = ts.map .str := by
        clear h h' hall
        induction l with
        | nil => exact ⟨[], rfl⟩
        | cons a l ih =>
          obtain ⟨ts, rfl⟩ := ih fun ⟨x, hx⟩ => hr ⟨x, List.mem_cons_of_mem _ hx⟩
          cases a with
          | str t => exact ⟨t :: ts, rfl⟩
          | ref x => exact absurd ⟨x, List.mem_cons_self⟩ hr
      obtain ⟨ts, ht⟩ := this
      exact ((h.2 hall).1 ts ht).trans ((h'.2 hall).1 ts ht).symm

theorem fast_det {W : World σ} {v : Obj} {s : σ} {r r' : Py (List Obj) × σ} (h : FastIs W v s r) (h' : FastIs W v s r') : r = r' := by
  cases he : W.exact v with
  | true => exact (h.1 he).trans (h'.1 he).symm
  | false =>
    have h := h.2 he
    have h' := h'.2 he
    rcases hi : W.iter v s with ⟨e | it, t⟩
    · cases hk : W.isTypeErr e with
      | true => exact (h.1 e t hi hk).trans (h'.1 e t hi hk).symm
      | false => exact (h.2.1 e t hi hk).trans (h'.2.1 e t hi hk).symm
    · exact (h.2.2 it t hi).trans (h'.2.2 it t hi).symm

theorem encode_unique {f : {σ : Type} → World σ → Obj → Obj → EM σ Obj} (h : EncodeIs f) (W : World σ) (self o : Obj) (s : σ) :
    f W self o s = encodeE W self o s := by
  refine then_det (h σ W self o s) (encodeBody_proven σ W self o s) fun b _ x y => bool_det b x y
    (fun x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => x.trans y.symm)
    fun x y => then_det x y fun _ _ x y => then_det x y fun b _ x y => bool_det b x y ?_ ?_
  · rintro ⟨q, q1, q2⟩ ⟨q', q1', q2'⟩
    obtain rfl := fast_det q1 q1'
    refine then_det q2 q2' fun _ _ x y => ?_
    obtain ⟨r, r1, r2⟩ := x
    obtain ⟨r', r1', r2'⟩ := y
    obtain rfl := join_det r1 r1'
    exact r2.trans r2'.symm
  · intro x y
    refine then_det x y fun _ _ x y => ?_
    obtain ⟨r, r1, r2⟩ := x
    obtain ⟨r', r1', r2'⟩ := y
    obtain rfl := join_det r1 r1'
    exact r2.trans r2'.symm

theorem floatstr_det {W : World σ} {a o : Obj} {s : σ} {r r' : Py Obj × σ} (h : FloatstrIs W a o s r) (h' : FloatstrIs W a o s r') :
    r = r' := by
  have special : ∀ {text : String} {s : σ},
      (Then (truthE W a s) r fun ok s => (ok = true → r = (.ok (.str text), s)) ∧ (ok = false → Then (W.repr o s) r fun t s =>
        r = (.error (.valueError ("Out of range float values are not JSON compliant: " ++ t)), s))) →
      (Then (truthE W a s) r' fun ok s => (ok = true → r' = (.ok (.str text), s)) ∧ (ok = false → Then (W.repr o s) r' fun t s =>
        r' = (.error (.valueError ("Out of range float values are not JSON compliant: " ++ t)), s))) → r = r' :=
    fun x y => then_det x y fun b _ x y => bool_det b x y (fun x y => x.trans y.symm)
      fun x y => then_det x y fun _ _ x y => x.trans y.symm
  exact then_det h h' fun _ _ x y => then_det x y fun b _ x y => bool_det b x y special fun x y =>
    then_det x y fun _ _ x y => then_det x y fun b _ x y => bool_det b x y special fun x y =>
    then_det x y fun _ _ x y => then_det x y fun b _ x y => bool_det b x y special fun x y => x.trans y.symm

theorem indent_det {W : World σ} {self : Obj} {s : σ} {r r' : Py Obj × σ} (h : IndentIs W self s r) (h' : IndentIs W self s r') :
    r = r' := then_det h h' fun i _ x y => by
  by_cases hi : i = none'
  · exact (x.1 hi).trans (y.1 hi).symm
  · exact then_det (x.2 hi) (y.2 hi) fun _ _ x y => then_det x y fun b _ x y => then_det x y fun _ _ x y =>
      bool_det b x y (fun x y => x.trans y.symm) fun x y => x.trans y.symm

theorem iterencode_unique {f : {σ : Type} → World σ → Obj → Obj → Obj → EM σ Ret} {g : {σ : Type} → World σ → Obj → Obj → EM σ Obj}
    (h : IterencodeIs f g) (W : World σ) (self o oneShot : Obj) (s : σ) :
    f W self o oneShot s = iterencodeE W self o oneShot s ∧ g W self o s = floatstrE W self o s := by
  refine ⟨?_, floatstr_det (h.2 σ W self o s) (floatstr_is W self o s)⟩
  refine then_det (h.1 σ W self o oneShot s) (iterencodeBody_proven.1 σ W self o oneShot s) fun _ _ x y => then_det x y
    fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
  obtain ⟨q, q1, q2⟩ := x
  obtain ⟨q', q1', q2'⟩ := y
  obtain rfl := indent_det q1 q1'
  refine then_det q2 q2' fun _ _ x y => then_det x y fun one _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y =>
    then_det x y fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
  by_cases hc : one = true ∧ W.hasC = true
  · exact then_det (x.1 hc.1 hc.2) (y.1 hc.1 hc.2) fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y =>
      x.trans y.symm
  · have : one = false ∨ W.hasC = false := by
      cases one
      · exact .inl rfl
      · exact .inr (by simpa using hc)
    exact (x.2 this).trans (y.2 this).symm

/-! ### `_make_iterencode` -/

theorem gen_det {W : World σ} {q r r' : Py α × (List Obj × σ)} (h : GenIs W q r) (h' : GenIs W q r') : r = r' := by
  rcases q with ⟨e | a, s⟩
  · cases hs : W.isStop e with
    | true => exact (h.2.1 e s rfl hs).trans (h'.2.1 e s rfl hs).symm
    | false => exact (h.2.2 e s rfl hs).trans (h'.2.2 e s rfl hs).symm
  · exact (h.1 a s rfl).trans (h'.1 a s rfl).symm

theorem noted_det {W : World σ} {note : EM σ String} {q r r' : Py α × (List Obj × σ)} (h : NotedIs W note q r)
    (h' : NotedIs W note q r') : r = r' := by
  rcases q with ⟨e | a, s⟩
  · cases hs : W.isExit e with
    | true => exact (h.2.1 e s rfl hs).trans (h'.2.1 e s rfl hs).symm
    | false =>
      exact then_det (h.2.2 e s rfl hs) (h'.2.2 e s rfl hs) fun _ _ x y => then_det x y
        fun _ _ x y => then_det x y fun _ _ x y => x.trans y.symm
  · exact (h.1 a s rfl).trans (h'.1 a s rfl).symm

theorem enter_det {A : Args σ} {o : Obj} {s : List Obj × σ} {r r' : Py Unit × (List Obj × σ)} (h : EnterIs A o s r)
    (h' : EnterIs A o s r') : r = r' := by
  cases hc : A.circular with
  | false => exact (h.1 hc).trans (h'.1 hc).symm
  | true =>
    by_cases ho : o ∈ s.1
    · exact (h.2.1 hc ho).trans (h'.2.1 hc ho).symm
    · exact (h.2.2 hc ho).trans (h'.2.2 hc ho).symm

theorem newline_det {W : World σ} {A : Args σ} {level : Nat} {s : σ} {r r' : Py Obj × σ} (h : NewlineIs W A level s r)
    (h' : NewlineIs W A level s r') : r = r' := then_det h h' fun _ _ x y => x.trans y.symm

theorem layout_det {W : World σ} {A : Args σ} {level : Nat} {s : σ} {r r' : Py (Obj × Obj) × σ} (h : LayoutIs W A level s r)
    (h' : LayoutIs W A level s r') : r = r' := by
  by_cases hi : A.indent = none'
  · exact (h.1 hi).trans (h'.1 hi).symm
  · obtain ⟨q, q1, q2⟩ := h.2 hi
    obtain ⟨q', q1', q2'⟩ := h'.2 hi
    obtain rfl := newline_det q1 q1'
    exact then_det q2 q2' fun _ _ x y => then_det x y fun _ _ x y => x.trans y.symm

theorem scalar_det {W : World σ} {A : Args σ} {v : Obj} {s : σ} {r r' : Py (Option Obj) × σ} (h : ScalarIs W A v s r)
    (h' : ScalarIs W A v s r') : r = r' := then_det h h' fun b _ x y => by
  cases b with
  | true => exact then_det (x.1 rfl) (y.1 rfl) fun _ _ x y => x.trans y.symm
  | false =>
    by_cases h1 : v = none'
    · exact (x.2.1 rfl h1).trans (y.2.1 rfl h1).symm
    · by_cases h2 : v = true'
      · exact (x.2.2.1 rfl h2).trans (y.2.2.1 rfl h2).symm
      · by_cases h3 : v = false'
        · exact (x.2.2.2.1 rfl h3).trans (y.2.2.2.1 rfl h3).symm
        · exact then_det (x.2.2.2.2 rfl h1 h2 h3) (y.2.2.2.2 rfl h1 h2 h3) fun b _ x y => bool_det b x y
            (fun x y => then_det x y fun _ _ x y => x.trans y.symm) fun x y => then_det x y fun b _ x y => bool_det b x y
            (fun x y => then_det x y fun _ _ x y => x.trans y.symm) fun x y => x.trans y.symm

theorem key_det {W : World σ} {A : Args σ} {v : Obj} {s : σ} {r r' : Py (Option Obj) × σ} (h : KeyIs W A v s r)
    (h' : KeyIs W A v s r') : r = r' := then_det h h' fun b _ x y => bool_det b x y (fun x y => x.trans y.symm) fun x y =>
  then_det x y fun b _ x y => by
  cases b with
  | true => exact then_det (x.1 rfl) (y.1 rfl) fun _ _ x y => x.trans y.symm
  | false =>
    by_cases h2 : v = true'
    · exact (x.2.1 rfl h2).trans (y.2.1 rfl h2).symm
    · by_cases h3 : v = false'
      · exact (x.2.2.1 rfl h3).trans (y.2.2.1 rfl h3).symm
      · by_cases h1 : v = none'
        · exact (x.2.2.2.1 rfl h1).trans (y.2.2.2.1 rfl h1).symm
        · refine then_det (x.2.2.2.2 rfl h2 h3 h1) (y.2.2.2.2 rfl h2 h3 h1) fun b _ x y => bool_det b x y
            (fun x y => then_det x y fun _ _ x y => x.trans y.symm) fun x y => then_det x y fun b _ x y => bool_det b x y
            (fun x y => x.trans y.symm) ?_
          rintro ⟨q, q1, q2⟩ ⟨q', q1', q2'⟩
          obtain rfl := className_det q1 q1'
          exact then_det q2 q2' fun _ _ x y => x.trans y.symm

theorem close_det {W : World σ} {A : Args σ} {line : Bool} {level : Nat} {bracket : String} {o : Obj} {s : List Obj × σ}
    {r r' : Py Unit × (List Obj × σ)} (h : CloseIs W A line level bracket o s r) (h' : CloseIs W A line level bracket o s r') :
    r = r' := by
  refine bool_det line h h' ?_ fun x y => then_det x y fun _ _ x y => x.trans y.symm
  rintro ⟨q, q1, q2⟩ ⟨q', q1', q2'⟩
  obtain rfl := newline_det q1 q1'
  exact then_det q2 q2' fun _ _ x y => then_det x y fun _ _ x y => then_det x y fun _ _ x y => x.trans y.symm

theorem pairs_det {W : World σ} {A : Args σ} {d : Obj} {s : σ} {r r' : Py Obj × σ} (h : PairsIs W A d s r) (h' : PairsIs W A d s r') :
    r = r' := then_det h h' fun b _ x y => then_det x y fun _ _ x y => bool_det b x y (fun x y => x.trans y.symm)
  fun x y => x.trans y.symm

theorem gens_det (W : World σ) (A : Args σ) : ∀ n : Nat,
    (∀ l level s r r', ListIs W A n l level s r → ListIs W A n l level s r' → r = r') ∧
    (∀ l it sep level i buf s r r', ListItemsIs W A n l it sep level i buf s r → ListItemsIs W A n l it sep level i buf s r' →
      r = r') ∧
    (∀ d level s r r', DictIs W A n d level s r → DictIs W A n d level s r' → r = r') ∧
    (∀ d it nl sep level first s r r', DictItemsIs W A n d it nl sep level first s r →
      DictItemsIs W A n d it nl sep level first s r' → r = r') ∧
    (∀ v level s r r', NestedIs W A n v level s r → NestedIs W A n v level s r' → r = r') ∧
    (∀ o level s r r', ObjIs W A n o level s r → ObjIs W A n o level s r' → r = r')
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h h'
    · rw [ListIs] at h h'; exact h.trans h'.symm
    · rw [ListItemsIs] at h h'; exact h.trans h'.symm
    · rw [DictIs] at h h'; exact h.trans h'.symm
    · rw [DictItemsIs] at h h'; exact h.trans h'.symm
    · rw [NestedIs] at h h'; exact h.trans h'.symm
    · rw [ObjIs] at h h'; exact h.trans h'.symm
  | n + 1 => by
    obtain ⟨dL, dLI, dD, dDI, dN, dO⟩ := gens_det W A n
    refine ⟨fun l level s r r' h h' => ?_, fun l it sep level i buf s r r' h h' => ?_, fun d level s r r' h h' => ?_,
      fun d it nl sep level first s r r' h h' => ?_, fun v level s r r' h h' => ?_, fun o level s r r' h h' => ?_⟩
    · rw [ListIs] at h h'
      obtain ⟨q, g, h⟩ := h
      obtain ⟨q', g', h'⟩ := h'
      have : q = q' := by
        refine then_det h h' fun b _ x y => ?_
        cases b with
        | false => exact (x.1 rfl).trans (y.1 rfl).symm
        | true =>
          obtain ⟨e, e1, x⟩ := x.2 rfl
          obtain ⟨e', e1', y⟩ := y.2 rfl
          obtain rfl := enter_det e1 e1'
          refine then_det x y fun _ _ x y => ?_
          obtain ⟨p, p1, x⟩ := x
          obtain ⟨p', p1', y⟩ := y
          obtain rfl := layout_det p1 p1'
          refine then_det x y fun p _ x y => ?_
          obtain ⟨b, b1, b2, x⟩ := x
          obtain ⟨b', b1', b2', y⟩ := y
          have hb : b = b' := by
            by_cases hi : A.indent = none'
            · exact (b1 hi).trans (b1' hi).symm
            · exact (b2 hi).trans (b2' hi).symm
          subst hb
          refine then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
          obtain ⟨m, m1, x⟩ := x
          obtain ⟨m', m1', y⟩ := y
          obtain rfl := dLI _ _ _ _ _ _ _ _ _ m1 m1'
          exact then_det x y fun _ _ x y => close_det x y
      subst this
      exact gen_det g g'
    · rw [ListItemsIs] at h h'
      refine then_det h h' fun x _ a b => ?_
      cases x with
      | none => exact (a.1 rfl).trans (b.1 rfl).symm
      | some v =>
        obtain ⟨q, p, ⟨c, c1, x⟩, n1, a⟩ := a.2 v rfl
        obtain ⟨q', p', ⟨c', c1', y⟩, n1', b⟩ := b.2 v rfl
        obtain rfl := scalar_det c1 c1'
        have : q = q' := by
          refine then_det x y fun t _ x y => ?_
          cases t with
          | none => exact then_det (x.2 rfl) (y.2 rfl) fun _ _ x y => dN _ _ _ _ _ x y
          | some t => exact then_det (x.1 t rfl) (y.1 t rfl) fun _ _ x y => x.trans y.symm
        subst this
        obtain rfl := noted_det n1 n1'
        exact then_det a b fun _ _ x y => dLI _ _ _ _ _ _ _ _ _ x y
    · rw [DictIs] at h h'
      obtain ⟨q, g, h⟩ := h
      obtain ⟨q', g', h'⟩ := h'
      have : q = q' := by
        refine then_det h h' fun b _ x y => ?_
        cases b with
        | false => exact (x.1 rfl).trans (y.1 rfl).symm
        | true =>
          obtain ⟨e, e1, x⟩ := x.2 rfl
          obtain ⟨e', e1', y⟩ := y.2 rfl
          obtain rfl := enter_det e1 e1'
          refine then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
          obtain ⟨p, p1, x⟩ := x
          obtain ⟨p', p1', y⟩ := y
          obtain rfl := layout_det p1 p1'
          refine then_det x y fun p _ x y => ?_
          obtain ⟨o, o1, x⟩ := x
          obtain ⟨o', o1', y⟩ := y
          obtain rfl := pairs_det o1 o1'
          refine then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
          obtain ⟨m, m1, x⟩ := x
          obtain ⟨m', m1', y⟩ := y
          obtain rfl := dDI _ _ _ _ _ _ _ _ _ m1 m1'
          exact then_det x y fun _ _ x y => close_det x y
      subst this
      exact gen_det g g'
    · rw [DictItemsIs] at h h'
      refine then_det h h' fun x _ a b => ?_
      cases x with
      | none => exact (a.1 rfl).trans (b.1 rfl).symm
      | some v =>
        obtain ⟨u, u1, a⟩ := a.2 v rfl
        obtain ⟨u', u1', b⟩ := b.2 v rfl
        obtain rfl := unpack_det u1 u1'
        refine then_det a b fun _ _ a b => ?_
        obtain ⟨c, c1, a⟩ := a
        obtain ⟨c', c1', b⟩ := b
        obtain rfl := key_det c1 c1'
        refine then_det a b fun key _ a b => ?_
        cases key with
        | none => exact dDI _ _ _ _ _ _ _ _ _ (a.1 rfl) (b.1 rfl)
        | some k =>
          obtain ⟨w, w1, w2, w3, a⟩ := a.2 k rfl
          obtain ⟨w', w1', w2', w3', b⟩ := b.2 k rfl
          have hw : w = w' := by
            cases first with
            | false => exact (w3 rfl).trans (w3' rfl).symm
            | true =>
              by_cases hn : nl = none'
              · exact (w1 rfl hn).trans (w1' rfl hn).symm
              · exact (w2 rfl hn).trans (w2' rfl hn).symm
          subst hw
          refine then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => ?_
          obtain ⟨q, p, ⟨c, c1, x⟩, n1, a⟩ := a
          obtain ⟨q', p', ⟨c', c1', y⟩, n1', b⟩ := b
          obtain rfl := scalar_det c1 c1'
          have : q = q' := by
            refine then_det x y fun t _ x y => ?_
            cases t with
            | none => exact dN _ _ _ _ _ (x.2 rfl) (y.2 rfl)
            | some t => exact (x.1 t rfl).trans (y.1 t rfl).symm
          subst this
          obtain rfl := noted_det n1 n1'
          exact then_det a b fun _ _ x y => dDI _ _ _ _ _ _ _ _ _ x y
    · rw [NestedIs] at h h'
      exact then_det h h' fun b _ x y => bool_det b x y (dL _ _ _ _ _) fun x y => then_det x y fun b _ x y =>
        bool_det b x y (dD _ _ _ _ _) (dO _ _ _ _ _)
    · rw [ObjIs] at h h'
      obtain ⟨q, g, c, c1, h⟩ := h
      obtain ⟨q', g', c', c1', h'⟩ := h'
      obtain rfl := scalar_det c1 c1'
      have : q = q' := by
        refine then_det h h' fun t _ x y => ?_
        cases t with
        | some t => exact (x.1 t rfl).trans (y.1 t rfl).symm
        | none =>
          refine then_det (x.2 rfl) (y.2 rfl) fun b _ x y => bool_det b x y (dL _ _ _ _ _) fun x y => then_det x y
            fun b _ x y => bool_det b x y (dD _ _ _ _ _) ?_
          rintro ⟨e, e1, x⟩ ⟨e', e1', y⟩
          obtain rfl := enter_det e1 e1'
          refine then_det x y fun _ _ x y => then_det x y fun _ _ x y => ?_
          obtain ⟨i, i', i1, i2, x⟩ := x
          obtain ⟨j, j', j1, j2, y⟩ := y
          obtain rfl := dO _ _ _ _ _ i1 j1
          obtain rfl := noted_det i2 j2
          exact then_det x y fun _ _ x y => x.trans y.symm
      subst this
      exact gen_det g g'

theorem make_unique {f : {σ : Type} → World σ → Args σ → Nat → Obj → Nat → EM σ Unit} (h : MakeIs f) (W : World σ) (A : Args σ)
    (fuel : Nat) (o : Obj) (level : Nat) (s : σ) : f W A fuel o level s = makeE W A fuel o level s := by
  obtain ⟨q, r, q1, r1, e⟩ := h σ W A fuel o level s
  obtain ⟨q', r', q1', r1', e'⟩ := makeBody_proven σ W A fuel o level s
  obtain rfl := (gens_det W A fuel).2.2.2.2.2 _ _ _ _ _ q1 q1'
  obtain rfl := gen_det r1 r1'
  exact e.trans e'.symm

end

/-! ### Wrong functions -/

namespace Wrong
open Tape

variable {σ : Type}

def ref (n : Nat) : Obj := .ref n
def self : Obj := .ref 9
def raises : Out := ⟨[], .exc (.valueError "x")⟩
def ok : Out := ⟨[], .dflt⟩
def closes : Out := ⟨[], .exc (.named "GeneratorExit" "")⟩

/-- A state with these objects, tape and attributes. -/
def st (kinds : List Kind) (tape : List Out := []) (attrs : List (String × Obj) := []) : TS := ⟨tape, [], kinds, attrs, []⟩

/-- The attributes of `JSONEncoder(allow_nan=False, indent=...)`. -/
def attrs (indent : Obj := none') : List (String × Obj) :=
  [("skipkeys", false'), ("ensure_ascii", true'), ("check_circular", true'), ("allow_nan", false'), ("sort_keys", false'),
    ("indent", indent), ("item_separator", .str ", "), ("key_separator", .str ": "), ("default", ref 8)]

/-- The attributes, the log, the notes and the outcome of two runs differ. -/
def view {α : Type} (r : Py α × TS) : Py α × List String × List (String × Obj) × List (PyExc × String) :=
  (r.1, r.2.log, r.2.attrs, r.2.notes)

theorem no {α : Type} [DecidableEq α] {r r' : Py α × TS} (h : r = r') (hv : view r ≠ view r') : False := hv (by rw [h])

/-! #### `__init__` -/

/-- The separators given are not used. -/
def initNoSeparators (W : World σ) (self : Obj) (a : Opts) : EM σ Unit := initE W self { a with separators := none' }
/-- `skipkeys` and `sort_keys` changed places. -/
def initSwapped (W : World σ) (self : Obj) (a : Opts) : EM σ Unit :=
  initE W self { a with skipkeys := a.sortKeys, sortKeys := a.skipkeys }
/-- `default` is stored even when it is `None`, which hides the method. -/
def initDefaultAlways (W : World σ) (self : Obj) (a : Opts) : EM σ Unit := do
  initE W self { a with default := none' }
  W.setattr self "default" a.default
/-- The separators are unpacked before anything is stored. -/
def initUnpackFirst (W : World σ) (self : Obj) (a : Opts) : EM σ Unit := do
  if a.separators ≠ none' then
    let _ ← unpackE W a.separators
  initE W self a

theorem initNoSeparators_wrong : ¬InitIs initNoSeparators := fun h =>
  no (init_unique h (world [.tuple [.str ",", .str ":"]] true) self { separators := ref 10 } (st [.tuple [.str ",", .str ":"]]))
    (by decide +kernel)
theorem initSwapped_wrong : ¬InitIs initSwapped := fun h =>
  no (init_unique h (world [] true) self { skipkeys := true' } (st [])) (by decide +kernel)
theorem initDefaultAlways_wrong : ¬InitIs initDefaultAlways := fun h =>
  no (init_unique h (world [] true) self {} (st [])) (by decide +kernel)
theorem initUnpackFirst_wrong : ¬InitIs initUnpackFirst := fun h =>
  no (init_unique h (world [.int 5] true) self { separators := ref 10 } (st [.int 5])) (by decide +kernel)

/-! #### `default` -/

/-- Returns `None`. -/
def defaultNone (_ : World σ) (_ : Obj) : EM σ Obj := pure none'
/-- The name of the type, not of `__class__`. -/
def defaultType (W : World σ) (o : Obj) : EM σ Obj := raise (.typeError s!"Object of type {W.typeName o} is not JSON serializable")
/-- Another text. -/
def defaultText (W : World σ) (o : Obj) : EM σ Obj := do
  let n ← classNameE W o
  raise (.typeError s!"{n} is not JSON serializable")

theorem defaultNone_wrong : ¬DefaultIs defaultNone := fun h =>
  no (default_unique h (world [.plain] true) (ref 10) (st [.plain])) (by decide +kernel)
theorem defaultType_wrong : ¬DefaultIs defaultType := fun h =>
  no (default_unique h (world [.cprop] true) (ref 10) (st [.cprop])) (by decide +kernel)
theorem defaultText_wrong : ¬DefaultIs defaultText := fun h =>
  no (default_unique h (world [.plain] true) (ref 10) (st [.plain])) (by decide +kernel)

/-! #### `encode` -/

/-- Always the ASCII function. -/
def encodeAscii (W : World σ) (self o : Obj) : EM σ Obj := do
  if ← isinstE W o .str then
    let _ ← W.getattr self "ensure_ascii"
    W.encodeStr true o
  else encodeE W self o
/-- Items that are not strings are left out. -/
def encodeLax (W : World σ) (self o : Obj) : EM σ Obj := fun s =>
  match encodeE W self o s with
  | (.error (.typeError _), s) => (.ok (.str ""), s)
  | r => r
/-- `iterencode` is called for a `str` too. -/
def encodeAlways (W : World σ) (self o : Obj) : EM σ Obj := do
  let chunks ← W.iterencode self o
  let l ← W.listOf chunks
  fun s => (joinE W l, s)

theorem encodeAscii_wrong : ¬EncodeIs encodeAscii := fun h =>
  no (encode_unique h (world [] true) self (.str "é") (st [] [] [("ensure_ascii", false')])) (by decide +kernel)
theorem encodeLax_wrong : ¬EncodeIs encodeLax := fun h =>
  no (encode_unique h (world [.plain, .list [ref 10]] true) self (ref 10) (st [.plain, .list [ref 10]] [⟨[], .obj (ref 11)⟩]))
    (by decide +kernel)
theorem encodeAlways_wrong : ¬EncodeIs encodeAlways := fun h =>
  no (encode_unique h (world [] true) self (.str "a") (st [])) (by decide +kernel)

/-! #### `iterencode` -/

/-- Two spaces for each unit of `indent`. -/
def iterIndent2 (W : World σ) (self o one : Obj) : EM σ Ret := fun s =>
  match iterencodeE W self o one s with
  | (.ok (.gen a x o), s) => (.ok (.gen { a with indent := match a.indent with | .str t => .str (t ++ t) | i => i } x o), s)
  | r => r
/-- The C encoder without `_one_shot`. -/
def iterAlwaysC (W : World σ) (self o _one : Obj) : EM σ Ret := iterencodeE W self o true'
/-- The separators changed places. -/
def iterSwapped (W : World σ) (self o one : Obj) : EM σ Ret := fun s =>
  match iterencodeE W self o one s with
  | (.ok (.gen a x o), s) => (.ok (.gen { a with keySep := a.itemSep, itemSep := a.keySep } x o), s)
  | r => r
/-- `allow_nan` is not looked at. -/
def floatstrAllows (W : World σ) (_ o : Obj) : EM σ Obj := floatstrE W true' o

theorem iterIndent2_wrong : ¬IterencodeIs iterIndent2 floatstrE := fun h =>
  no (iterencode_unique h (world [.int 2] true) self none' false' (st [.int 2] [] (attrs (ref 10)))).1 (by decide +kernel)
theorem iterAlwaysC_wrong : ¬IterencodeIs iterAlwaysC floatstrE := fun h =>
  no (iterencode_unique h (world [] true) self none' false' (st [] [] attrs)).1 (by decide +kernel)
theorem iterSwapped_wrong : ¬IterencodeIs iterSwapped floatstrE := fun h =>
  no (iterencode_unique h (world [] true) self none' false' (st [] [] attrs)).1 (by decide +kernel)
theorem floatstrAllows_wrong : ¬IterencodeIs iterencodeE floatstrAllows := fun h =>
  no (iterencode_unique h (world [.flt "nan"] true) false' (ref 10) false' (st [.flt "nan"])).2 (by decide +kernel)

/-! #### `_make_iterencode` -/

/-- Arguments as `iterencode` gives them. -/
def cargs : CArgs := ⟨true, ref 8, true, none', .str ": ", .str ", ", false', false', false'⟩

/-- The whole text is one chunk at the end, and none when anything raises: `''.join` cannot tell. -/
def makeOneChunk (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit := do
  makeE { W with emit := fun _ => pure () } A fuel o level
  W.emit (.str "")
/-- A note for `GeneratorExit` too. -/
def makeNotesExit (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  makeE { W with isExit := fun _ => false } A fuel o level
/-- No notes. -/
def makeNoNotes (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  makeE { W with callNote := fun _ _ _ => pure () } A fuel o level
/-- No circular check. -/
def makeNoCheck (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  makeE W { A with circular := false } fuel o level
/-- Keys are never sorted. -/
def makeUnsorted (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  makeE { W with sorted := fun o => pure o } A fuel o level
/-- `add_note` is looked up after the text was built. -/
def makeLateNote (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  makeE { W with getNote := fun _ => pure none', callNote := fun e _ t => do let f ← W.getNote e; W.callNote e f t } A fuel o level
/-- `_indent is not None` is tested where the source tests `newline_indent is not None`: a `None` of `+` is a chunk like others. -/
def makeIndentTest (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit :=
  let back (o : Obj) : Obj := if o = ref 99 then none' else o
  makeE { W with
    add := fun a b => do let r ← W.add (back a) (back b); pure (if r = none' then ref 99 else r)
    emit := fun o => W.emit (back o) } A fuel o level
def list1 : List Kind := [.list [.str "a", none']]

theorem makeOneChunk_wrong : ¬MakeIs makeOneChunk := fun h =>
  no (make_unique h (world list1 true) (cargs.args (world list1 true)) 9 (ref 10) 0 (st list1)) (by decide +kernel)
theorem makeNotesExit_wrong : ¬MakeIs makeNotesExit := fun h =>
  no (make_unique h (world list1 true) (cargs.args (world list1 true)) 9 (ref 10) 0 (st list1 [closes])) (by decide +kernel)
theorem makeNoNotes_wrong : ¬MakeIs makeNoNotes := fun h =>
  no (make_unique h (world [.list [ref 10]] true) (cargs.args (world [.list [ref 10]] true)) 9 (ref 10) 0 (st [.list [ref 10]]))
    (by decide +kernel)
theorem makeNoCheck_wrong : ¬MakeIs makeNoCheck := fun h =>
  no (make_unique h (world [.list [ref 10]] true) (cargs.args (world [.list [ref 10]] true)) 9 (ref 10) 0 (st [.list [ref 10]]))
    (by decide +kernel)
/-- The `repr` of the key and `add_note` both raise: the first of the two is the outcome. -/
theorem makeLateNote_wrong : ¬MakeIs makeLateNote := fun h =>
  let ks : List Kind := [.dict [(.str "a", ref 11)], .plain]
  let W := { world ks true with
    getNote := fun _ => raise (.valueError "lookup")
    repr := fun _ => raise (.valueError "repr") }
  no (make_unique h W { cargs.args W with default := fun _ => raise (.valueError "default") } 9 (ref 10) 0 (st ks))
    (by decide +kernel)
/-- `'\n' + _indent * 1` is `None`, and the separator takes it: no line break before the key, and none before the brace. -/
theorem makeIndentTest_wrong : ¬MakeIs makeIndentTest := fun h =>
  let ks : List Kind := [.dict [(.str "a", none')], .plain]
  let W := world ks true
  let d : Out := ⟨[], .dflt⟩
  no (make_unique h W { cargs.args W with indent := ref 11, itemSep := ref 11 } 9 (ref 10) 0
    (st ks [d, ⟨[], .obj (ref 11)⟩, ⟨[], .obj none'⟩])) (by decide +kernel)
theorem makeUnsorted_wrong : ¬MakeIs makeUnsorted := fun h =>
  let ks : List Kind := [.dict [(.str "b", none'), (.str "a", none')]]
  let W := { world ks true with sorted := fun _ => raise (.typeError "unsortable") }
  no (make_unique h W { cargs.args W with sortKeys := true' } 9 (ref 10) 0 (st ks)) (by decide +kernel)

end Wrong

end PyLean.JsonMod.EncObj
