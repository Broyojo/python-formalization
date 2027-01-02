import PyLean.TextLibs.Idn.Labels

/-! Lib/encodings/idna.py: the laws of the codec. What is said of the loops over the labels: the first label that fails gives the exception, and its place in the input is a sum of lengths; when none fails the answers are joined. -/

namespace PyLean.TextLibs.Idn

set_option linter.unusedSimpArgs false

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res Er raiseD toAscii asciiR typeE released cut encodeT codecDecode Law)
open PyLean.TextLibs.Spr (Ucd)

/-! ### Labels -/
theorem split_ne (p : Nat → Bool) (t : List Nat) : split p t ≠ [] := by
  cases t with
  | nil => simp [split]
  | cons c l => unfold split; split; simp; split <;> simp
/-- No piece has a member with p, and the pieces with a full stop between them are t, where each member with p is a full stop. -/
theorem split_spec (p : Nat → Bool) : ∀ t : List Nat, (∀ l ∈ split p t, ∀ c ∈ l, p c = false) ∧ List.intercalate [46] (split p t) = t.map fun c => if p c then 46 else c
  | [] => by simp [split, List.intercalate]
  | c :: t => by
    obtain ⟨a, b⟩ := split_spec p t; unfold split; split <;> rename_i h
    · refine ⟨by simpa using a, ?_⟩
      obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil (split_ne p t); rw [e] at b ⊢
      rw [List.map_cons, if_pos h, ← b]; simp [List.intercalate, List.intersperse]
    · obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil (split_ne p t); rw [e] at a b ⊢; simp only []
      refine ⟨fun l m d n => ?_, ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · rcases List.mem_cons.1 n with rfl | n
          · simpa using h
          · exact a x (by simp) d n
        · exact a l (by simp [m]) d n
      · rw [List.map_cons, if_neg h, ← b]; cases r <;> simp [List.intercalate, List.intersperse]
/-- sum(len(l) for l in L) -/
def lengths (L : List (List Nat)) : Nat := (L.map List.length).sum
/-- f raises something for the label l. -/
def Fails {α : Type} (f : List Nat → Res α) (l : List Nat) : Prop := ∃ e, f l = .error e
theorem each_cases {α : Type} (f : List Nat → Res α) : ∀ L : List (List Nat), (∃ i l e, FirstAt (Fails f) L i l ∧ f l = .error e) ∨ ∃ R : List α, L.map f = R.map .ok
  | [] => .inr ⟨[], rfl⟩
  | l :: L => by
    cases h : f l with
    | error e => exact .inl ⟨0, l, e, ⟨rfl, ⟨e, h⟩, fun j d k => by omega⟩, h⟩
    | ok x =>
      rcases each_cases f L with ⟨i, m, e, ⟨a, b, c⟩, k⟩ | ⟨R, k⟩
      · refine .inl ⟨i + 1, m, e, ⟨a, b, fun j d g q => ?_⟩, k⟩
        cases j with
        | zero => simp at q; subst q; rintro ⟨e', w⟩; rw [h] at w; cases w
        | succ j => exact c j d (by omega) q
      · exact .inr ⟨x :: R, by rw [List.map_cons, h, k]; rfl⟩
theorem ok_not {α : Type} {f : List Nat → Res α} {L : List (List Nat)} {R : List α} (k : L.map f = R.map .ok) {i : Nat} {l : List Nat} : ¬FirstAt (Fails f) L i l := fun ⟨a, ⟨e, b⟩, _⟩ => by
  have h : f l ∈ L.map f := List.mem_map_of_mem (List.mem_of_getElem? a)
  rw [k, b] at h; simp at h
/-- What s is behind the labels L -/
def after (ent : Nat → Nat) (ext : Nat → Nat → Nat) (s : Nat) (L : List (List Nat)) : Nat := L.foldl (fun s l => ext (ent s) l.length) s
theorem eachL_err {α : Type} {f : List Nat → Res α} {mv : Nat → Ex → Ex} {ent : Nat → Nat} {ext : Nat → Nat → Nat} {l : List Nat} {e : Ex} (k : f l = .error e) :
    ∀ {L : List (List Nat)} {i s : Nat} {r : List α}, FirstAt (Fails f) L i l → eachL f mv ent ext L s r = .error (mv (ent (after ent ext s (L.take i))) e)
  | [], i, s, r, h => by simp [FirstAt] at h
  | m :: L, 0, s, r, h => by have e := h.1; simp at e; subst e; unfold eachL; rw [k]; rfl
  | m :: L, i + 1, s, r, h => by
    unfold eachL; cases q : f m with
    | error e' => exact absurd ⟨e', q⟩ (h.2.2 0 m (by omega) rfl)
    | ok x => simp only []; rw [eachL_err k (L := L) (i := i) ⟨h.1, h.2.1, fun j d g w => h.2.2 (j + 1) d (by omega) w⟩]; rfl
theorem eachL_ok {α : Type} {f : List Nat → Res α} {mv : Nat → Ex → Ex} {ent : Nat → Nat} {ext : Nat → Nat → Nat} :
    ∀ {L : List (List Nat)} {R : List α} {s : Nat} {r : List α}, L.map f = R.map .ok → eachL f mv ent ext L s r = .ok (r ++ R, after ent ext s L)
  | [], R, s, r, h => by cases R with | nil => simp [eachL, after] | cons x R => simp at h
  | m :: L, [], s, r, h => by simp at h
  | m :: L, x :: R, s, r, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h; unfold eachL; rw [h.1]; simp only []; rw [eachL_ok h.2, List.append_assoc]; rfl
theorem okmap_inj {α : Type} {f : List Nat → Res α} {L : List (List Nat)} {R Q : List α} (a : L.map f = R.map .ok) (b : L.map f = Q.map .ok) : R = Q :=
  List.map_inj_right (f := (Except.ok : α → Res α)) (fun _ _ h => by cases h; rfl) |>.1 (a.symm.trans b)
/-- The law of a loop over the labels L: bad says what the first exception becomes, at the label i, and good what the answers give. -/
def LoopAt {α β : Type} (f : List Nat → Res α) (L : List (List Nat)) (bad : Nat → Ex → Ex) (good : List α → β) (r : Res β) : Prop :=
  (∀ i l e, FirstAt (Fails f) L i l → f l = .error e → r = .error (bad i e)) ∧ ∀ R : List α, L.map f = R.map .ok → r = .ok (good R)
theorem loop_iff {α β : Type} {f : List Nat → Res α} {mv : Nat → Ex → Ex} {ent : Nat → Nat} {ext : Nat → Nat → Nat} {L : List (List Nat)} {bad : Nat → Ex → Ex} {good : List α → β} {fin : List α → Nat → β} {r : Res β}
    (hb : ∀ i l, FirstAt (Fails f) L i l → ∀ e, bad i e = mv (ent (after ent ext 0 (L.take i))) e) (hg : ∀ R : List α, L.map f = R.map .ok → good R = fin R (after ent ext 0 L)) :
    LoopAt f L bad good r ↔ r = (match eachL f mv ent ext L 0 [] with | .error e => .error e | .ok (R, s) => .ok (fin R s)) := by
  rcases each_cases f L with ⟨i, l, e, h, k⟩ | ⟨R, h⟩
  · rw [eachL_err k h]; simp only []; rw [← hb i l h]
    exact ⟨fun q => q.1 i l e h k, fun q => ⟨fun j m e' g w => by obtain ⟨rfl, rfl⟩ := h.one g; rw [k] at w; cases w; exact q, fun R g => absurd h (ok_not g)⟩⟩
  · rw [eachL_ok h]; simp only [List.nil_append]; rw [← hg R h]
    exact ⟨fun q => q.2 R h, fun q => ⟨fun i l e g _ => absurd g (ok_not h), fun Q g => by rw [okmap_inj g h]; exact q⟩⟩
theorem after_plain : ∀ (L : List (List Nat)) (s : Nat), after id (fun s n => s + n + 1) s L = s + lengths L + L.length
  | [], s => by simp [after, lengths]
  | l :: L, s => by have := after_plain L (s + l.length + 1); simp [after, lengths] at this ⊢; omega
theorem after_bump : ∀ (L : List (List Nat)) (s : Nat), (∀ l ∈ L, l ≠ []) → 0 < s → after bump (· + ·) s L = s + lengths L + L.length
  | [], s, _, _ => by simp [after, lengths]
  | l :: L, s, h, g => by
    have := after_bump L (bump s + l.length) (fun m q => h m (by simp [q])) (by unfold bump; split <;> omega)
    simp [after, lengths] at this ⊢; rw [this]; unfold bump; split <;> omega
theorem after_bump0 : ∀ (L : List (List Nat)), (∀ l ∈ L, l ≠ []) → after bump (· + ·) 0 L = lengths L + (L.length - 1) ∧ bump (after bump (· + ·) 0 L) = lengths L + L.length
  | [], _ => by simp [after, lengths, bump]
  | l :: L, h => by
    have p : 0 < l.length := List.length_pos_iff.2 (h l (by simp))
    have := after_bump L l.length (fun m q => h m (by simp [q])) p
    have e : after bump (· + ·) 0 (l :: L) = l.length + lengths L + L.length := by
      have z : bump 0 + l.length = l.length := by simp [bump]
      rw [← this]; show List.foldl _ (bump 0 + l.length) L = _; rw [z]; rfl
    have z : lengths (l :: L) = l.length + lengths L := by simp [lengths]
    have y : (l :: L).length = L.length + 1 := rfl
    rw [e, z, y]; refine ⟨by omega, ?_⟩; unfold bump; rw [if_pos (by omega)]; omega
theorem glue_eq : ∀ (R : List (List Nat)) (r : List Nat), r ≠ [] → R.foldl glue r = r ++ (R.map fun b => 46 :: b).flatten
  | [], r, _ => by simp
  | b :: R, r, h => by rw [List.foldl_cons, glue_eq R _ (by simp [glue, h])]; simp [glue, h]
/-- The answers with a full stop between them -/
theorem glue_join {R : List (List Nat)} (h : ∀ b ∈ R, b ≠ []) : R.foldl glue [] = List.intercalate [46] R := by
  cases R with
  | nil => simp [List.intercalate]
  | cons b R =>
    have g : ∀ (R : List (List Nat)) (b : List Nat), List.intercalate [46] (b :: R) = b ++ (R.map fun b => 46 :: b).flatten := fun R => by
      induction R with
      | nil => intro b; simp [List.intercalate]
      | cons c R ih => intro b; have := ih c; simp [List.intercalate, List.intersperse] at this ⊢; rw [this]
    rw [List.foldl_cons, glue_eq _ _ (by simpa [glue] using h b (by simp)), g]; simp [glue]
theorem answers_ne {u : Ucd} {L R : List (List Nat)} (h : L.map (toASCII u) = R.map .ok) : ∀ b ∈ R, b ≠ [] := fun b m => by
  have k : (.ok b : Res (List Nat)) ∈ L.map (toASCII u) := by rw [h]; exact List.mem_map_of_mem m
  obtain ⟨l, _, e⟩ := List.mem_map.1 k; exact toASCII_ne e
theorem toASCII_nil (u : Ucd) : Fails (toASCII u) [] := ⟨_, ((toASCII_law u [] _).2 rfl).1 (by simp [Plain]) |>.1 rfl⟩
theorem labels_ne {u : Ucd} {L R : List (List Nat)} (h : L.map (toASCII u) = R.map .ok) : ∀ l ∈ L, l ≠ [] := by
  rintro l m rfl; obtain ⟨e, k⟩ := toASCII_nil u
  have : toASCII u [] ∈ L.map (toASCII u) := List.mem_map_of_mem m
  rw [h, k] at this; simp at this
theorem before_ne {u : Ucd} {L : List (List Nat)} {i : Nat} {l : List Nat} (h : FirstAt (Fails (toASCII u)) L i l) : ∀ m ∈ L.take i, m ≠ [] := by
  rintro m g rfl; obtain ⟨j, q, e⟩ := List.mem_take_iff_getElem.1 g
  exact h.2.2 j [] (by omega) (by rw [List.getElem?_eq_getElem (by omega), e]) (toASCII_nil u)

/-! ### Codec.encode() -/
/-- errors is not 'strict': the UnicodeError, with format(errors), before anything else -/
def StrictAt {β : Type} (e : Er) (r : Res β) (A : Prop) : Prop :=
  (e = .str (cs "strict") → A) ∧ (∀ t, e = .str t ∧ t ≠ cs "strict" ∨ e = .other t → r = .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t)))
theorem strict_iff {β : Type} {e : Er} {r : Res β} {A : Prop} {k : Res β} (h : A ↔ r = k) : StrictAt e r A ↔ r = (strictOnly e >>= fun _ => k) := by
  unfold StrictAt strictOnly; cases e with
  | str t =>
    simp only []; split <;> rename_i g
    · exact ⟨fun q => q.2 t (.inl ⟨rfl, g⟩), fun q => ⟨fun w => absurd (Er.str.inj w) g, fun s w => by rcases w with ⟨w, _⟩ | w; cases w; exact q; cases w⟩⟩
    · have g := Classical.not_not.1 g; subst g
      exact ⟨fun q => h.1 (q.1 rfl), fun q => ⟨fun _ => h.2 q, fun s w => by rcases w with ⟨w, n⟩ | w; cases w; exact absurd rfl n; cases w⟩⟩
  | other t => exact ⟨fun q => q.2 t (.inr rfl), fun q => ⟨fun w => (nomatch w), fun s w => by rcases w with ⟨w, n⟩ | w; cases w; cases w; exact q⟩⟩
/-- An input that is false gives the empty answer, and the exception of bool(input) goes on; A is for the other ones. -/
def TruthAt {β : Type} (i : Src) (r : Res (List β × Nat)) (A : Prop) : Prop :=
  (∀ e, i.truth = .error e → r = .error e) ∧ (i.truth = .ok false → r = .ok ([], 0)) ∧ (i.truth = .ok true → A)
theorem truth_iff {β : Type} {i : Src} {r : Res (List β × Nat)} {A : Prop} {k : Res (List β × Nat)} (h : A ↔ r = k) : TruthAt i r A ↔ r = (i.truth >>= fun b => if b = false then .ok ([], 0) else k) := by
  unfold TruthAt; cases i.truth with
  | error e => exact ⟨fun q => q.1 e rfl, fun q => ⟨fun _ w => by cases w; exact q, fun w => (nomatch w), fun w => (nomatch w)⟩⟩
  | ok b => cases b with
    | false => exact ⟨fun q => q.2.1 rfl, fun q => ⟨fun _ w => (nomatch w), fun _ => q, fun w => by simp at w⟩⟩
    | true => exact ⟨fun q => h.1 (q.2.2 rfl), fun q => ⟨fun _ w => (nomatch w), fun w => by simp at w, fun _ => h.2 q⟩⟩
theorem firstLabel_some {p : List Nat → Bool} : ∀ {L : List (List Nat)} {n i : Nat} {l : List Nat}, FirstAt (p · = true) L i l → firstLabel p L n = some (n + lengths (L.take i) + i, l)
  | [], n, i, l, h => by simp [FirstAt] at h
  | m :: L, n, 0, l, h => by have e := h.1; simp at e; subst e; have := h.2.1; unfold firstLabel; rw [if_pos this]; simp [lengths]
  | m :: L, n, i + 1, l, h => by
    unfold firstLabel; rw [if_neg (h.2.2 0 m (by omega) rfl), firstLabel_some (L := L) (i := i) ⟨h.1, h.2.1, fun j d g w => h.2.2 (j + 1) d (by omega) w⟩]
    simp [lengths]; omega
theorem firstLabel_none {p : List Nat → Bool} : ∀ {L : List (List Nat)} {n : Nat}, (∀ l ∈ L, ¬p l = true) → firstLabel p L n = none
  | [], n, _ => rfl
  | m :: L, n, h => by unfold firstLabel; rw [if_neg (h m (by simp)), firstLabel_none fun l g => h l (by simp [g])]
theorem first_or {P : List Nat → Prop} [DecidablePred P] : ∀ L : List (List Nat), (∃ i l, FirstAt P L i l) ∨ ∀ l ∈ L, ¬P l
  | [] => .inr (by simp)
  | m :: L => by
    by_cases h : P m
    · exact .inl ⟨0, m, rfl, h, fun j d k => by omega⟩
    · rcases first_or (P := P) L with ⟨i, l, a, b, c⟩ | k
      · refine .inl ⟨i + 1, l, a, b, fun j d g q => ?_⟩
        cases j with
        | zero => simp at q; subst q; exact h
        | succ j => exact c j d (by omega) q
      · exact .inr fun l g => by rcases List.mem_cons.1 g with rfl | g; exact h; exact k l g
/-- Where the label i begins in the input -/
def start (L : List (List Nat)) (i : Nat) : Nat := lengths (L.take i) + i
/-- Codec.encode() of a text of ASCII that is not empty, with the labels L: an empty label before the last one, and then one of 64 characters or more -/
def FastAt (t : T) (L : List (List Nat)) (r : Res (List Nat × Nat)) : Prop :=
  (∀ i l, FirstAt (· = []) L.dropLast i l → r = .error (.enc idna t (start L.dropLast i) (start L.dropLast i + 1) (cs "label empty"))) ∧
  ((∀ l ∈ L.dropLast, l ≠ []) → (∀ i l, FirstAt (64 ≤ ·.length) L i l → r = .error (.enc idna t (start L i) (start L i + l.length) (cs "label too long"))) ∧
    ((∀ l ∈ L, l.length < 64) → r = .ok (t, t.length)))
/-- The labels without an empty one at the end, and the dot that stands for this one -/
def Cut (L L' : List (List Nat)) (d : List Nat) : Prop := (L.getLast? = some [] → L' = L.dropLast ∧ d = [46]) ∧ (L.getLast? ≠ some [] → L' = L ∧ d = [])
theorem cut_iff {L L' : List (List Nat)} {d : List Nat} : Cut L L' d ↔ L' = (cutLast L).1 ∧ d = dot (cutLast L).2 := by
  unfold Cut cutLast; split <;> rename_i h <;> simp [h, dot]
def EncodeTextAt (u : Ucd) (t : T) (r : Res (List Nat × Nat)) : Prop :=
  (Plain t → FastAt t (split isStop t) r) ∧
  (¬Plain t → ∀ L d, Cut (split isDot t) L d → LoopAt (toASCII u) L (fun i => movedE t (start L i)) (fun R => (List.intercalate [46] R ++ d, t.length)) r)
theorem encodeText_iff {u : Ucd} {t : T} {r : Res (List Nat × Nat)} : EncodeTextAt u t r ↔ r = encodeS u t := by
  unfold EncodeTextAt encodeS
  refine toAscii_cases (f := fun b => (match firstLabel (·.length == 0) (split isStop b).dropLast 0 with
    | some (n, _) => .error (encE t n (n + 1) (cs "label empty"))
    | none => match firstLabel (·.length ≥ 64) (split isStop b) 0 with
      | some (n, l) => .error (encE t n (n + l.length) (cs "label too long"))
      | none => .ok (b, t.length) : Res (List Nat × Nat))) (fun _ => ?_) fun _ _ _ _ => ?_
  · unfold FastAt; generalize split isStop t = L
    rcases first_or (P := fun l : List Nat => l = []) L.dropLast with ⟨i, l, h⟩ | h
    · have k : FirstAt (fun l : List Nat => (l.length == 0) = true) L.dropLast i l := by simpa [FirstAt] using h
      rw [firstLabel_some k]; simp only [Nat.zero_add]
      exact ⟨fun q => q.1 i l h, fun q => ⟨fun j m g => by obtain ⟨rfl, rfl⟩ := h.one g; exact q, fun n => absurd h.2.1 (n l (List.mem_of_getElem? h.1))⟩⟩
    · rw [firstLabel_none (by simpa using h)]; simp only []
      rcases first_or (P := fun l : List Nat => 64 ≤ l.length) L with ⟨i, l, g⟩ | g
      · have k : FirstAt (fun l : List Nat => decide (l.length ≥ 64) = true) L i l := by simpa [FirstAt] using g
        rw [firstLabel_some k]; simp only [Nat.zero_add]
        exact ⟨fun q => (q.2 h).1 i l g, fun q => ⟨fun j m w => absurd w.2.1 (h m (List.mem_of_getElem? w.1)), fun _ => ⟨fun j m w => by obtain ⟨rfl, rfl⟩ := g.one w; exact q, fun n => by have := n l (List.mem_of_getElem? g.1); have := g.2.1; omega⟩⟩⟩
      · rw [firstLabel_none (by simpa using g)]; simp only []
        exact ⟨fun q => (q.2 h).2 (fun l m => by have := g l m; omega), fun q => ⟨fun j m w => absurd w.2.1 (h m (List.mem_of_getElem? w.1)), fun _ => ⟨fun j m w => absurd w.2.1 (g m (List.mem_of_getElem? w.1)), fun _ => q⟩⟩⟩
  · rcases hL : cutLast (split isDot t) with ⟨L, b⟩
    have one : (∀ L' d, Cut (split isDot t) L' d → LoopAt (toASCII u) L' (fun i => movedE t (start L' i)) (fun R => (List.intercalate [46] R ++ d, t.length)) r) ↔
        LoopAt (toASCII u) L (fun i => movedE t (start L i)) (fun R => (List.intercalate [46] R ++ dot b, t.length)) r :=
      ⟨fun q => q _ _ (cut_iff.2 (by rw [hL]; exact ⟨rfl, rfl⟩)), fun q L' d k => by obtain ⟨rfl, rfl⟩ := cut_iff.1 k; rw [hL]; exact q⟩
    rw [one, loop_iff (mv := movedE t) (ent := id) (ext := fun s n => s + n + 1) (fin := fun R _ => (R.foldl glue [] ++ dot b, t.length))]
    · simp only [bind, Except.bind, pure, Except.pure]; cases eachL (toASCII u) (movedE t) id (fun s n => s + n + 1) L 0 [] <;> rfl
    · intro i l h e; rw [after_plain]; have : (L.take i).length = i := List.length_take_of_le (by have := (List.getElem?_eq_some_iff.1 h.1).1; omega)
      simp [start, this]
    · intro R h; rw [glue_join (answers_ne h)]
/-- Codec.encode(input, errors='strict') -/
def EncodeAt (u : Ucd) (a : Src × Option Er) (r : Res (List Nat × Nat)) : Prop :=
  StrictAt (a.2.getD (.str (cs "strict"))) r (TruthAt a.1 r (match a.1 with
    | .str t => EncodeTextAt u t r
    | i => r = .error (.exc "AttributeError" (cs "'" ++ cut 100 i.kind ++ cs "' object has no attribute 'encode'"))))
theorem encode_law (u : Ucd) : Law (EncodeAt u) fun a => encode u a.1 a.2 := fun ⟨i, e⟩ r => by
  unfold EncodeAt encode; refine strict_iff (truth_iff ?_); cases i <;> first | exact encodeText_iff | exact Iff.rfl

/-! ### Codec.decode() -/
theorem holds_iff : ∀ b : List Nat, holds b = true ↔ ∃ x y, b = x ++ xn ++ y
  | [] => by simp [holds, xn, cs]
  | c :: l => by
    unfold holds; rw [Bool.or_eq_true, decide_eq_true_iff, holds_iff l]; constructor
    · rintro (h | ⟨x, y, rfl⟩)
      · exact ⟨[], (c :: l).drop 4, by rw [List.nil_append, ← h, List.take_append_drop]⟩
      · exact ⟨c :: x, y, rfl⟩
    · rintro ⟨x, y, h⟩; cases x with
      | nil => left; rw [h]; simp [xn, cs]
      | cons d x => right; simp at h; exact ⟨x, y, by simp [h.2]⟩
/-- Codec.decode() of the bytes b, which are not empty -/
def DecodeBytesAt (u : Ucd) (b : List Nat) (r : Res (T × Nat)) : Prop :=
  (Plain b ∧ (¬∃ x y, Spr.lowerB b = x ++ xn ++ y) → r = .ok (b, b.length)) ∧
  (¬(Plain b ∧ ¬∃ x y, Spr.lowerB b = x ++ xn ++ y) → ∀ L d, Cut (split isStop b) L d →
    LoopAt (fun l => toUnicode u (.bytes l)) L (fun i => movedD b (start L i)) (fun R => (List.intercalate [46] R ++ d, b.length)) r)
theorem decodeBytes_iff {u : Ucd} {b : List Nat} {r : Res (T × Nat)} : DecodeBytesAt u b r ↔ r = decodeS u b := by
  rcases hL : cutLast (split isStop b) with ⟨L, q⟩
  have one : (∀ L' d, Cut (split isStop b) L' d → LoopAt (fun l => toUnicode u (.bytes l)) L' (fun i => movedD b (start L' i)) (fun R => (List.intercalate [46] R ++ d, b.length)) r) ↔
      r = (do let (r, _) ← eachL (fun l => toUnicode u (.bytes l)) (movedD b) id (fun s n => s + n + 1) L 0 []; return (joinDot r ++ dot q, b.length)) := by
    have : (∀ L' d, Cut (split isStop b) L' d → LoopAt (fun l => toUnicode u (.bytes l)) L' (fun i => movedD b (start L' i)) (fun R => (List.intercalate [46] R ++ d, b.length)) r) ↔
        LoopAt (fun l => toUnicode u (.bytes l)) L (fun i => movedD b (start L i)) (fun R => (List.intercalate [46] R ++ dot q, b.length)) r :=
      ⟨fun q => q _ _ (cut_iff.2 (by rw [hL]; exact ⟨rfl, rfl⟩)), fun q L' d k => by obtain ⟨rfl, rfl⟩ := cut_iff.1 k; rw [hL]; exact q⟩
    rw [this, loop_iff (mv := movedD b) (ent := id) (ext := fun s n => s + n + 1) (fin := fun R _ => (joinDot R ++ dot q, b.length))]
    · simp only [bind, Except.bind, pure, Except.pure]; cases eachL (fun l => toUnicode u (.bytes l)) (movedD b) id (fun s n => s + n + 1) L 0 [] <;> rfl
    · intro i l h e; rw [after_plain]; have : (L.take i).length = i := List.length_take_of_le (by have := (List.getElem?_eq_some_iff.1 h.1).1; omega)
      simp [start, this]
    · intro R h; rfl
  unfold DecodeBytesAt decodeS; rw [one, ← holds_iff]; simp only [hL, hasAce]; split <;> rename_i h
  · simp only [h]; exact ⟨fun k => k.2 (by simp), fun k => ⟨fun n => by simp at n, fun _ => k⟩⟩
  · rcases notPlain_or b with p | ⟨n, i, p⟩
    · rw [asciiStr_ok p]; exact ⟨fun k => k.1 ⟨p, h⟩, fun k => ⟨fun _ => k, fun n => absurd ⟨p, h⟩ n⟩⟩
    · rw [asciiStr_err p]; exact ⟨fun k => k.2 (fun q => n q.1), fun k => ⟨fun q => absurd q.1 n, fun _ => k⟩⟩
/-- bytes(input) of an input that is true -/
def BytesOfAt (i : Src) (q : Res (List Nat)) : Prop := match i with
  | .bytes _ b => q = .ok b
  | .view (some (b, _)) => q = .ok b
  | .view none => q = .error (.exc "ValueError" (cs "operation forbidden on released memoryview object"))
  | .mmap (some b) => q = .ok b
  | .mmap none => q = .error (.exc "ValueError" (cs "mmap closed or invalid"))
  | .array b _ => q = .ok b
  | .str _ => q = .error (.exc "TypeError" (cs "string argument without an encoding"))
  | .int _ n => (0 ≤ n → q = .ok (List.replicate n.toNat 0)) ∧ (n < 0 ∧ -9223372036854775808 ≤ n → q = .error (.exc "ValueError" (cs "negative count"))) ∧
      (n < -9223372036854775808 → q = .error (.exc "OverflowError" (cs "cannot fit 'int' into an index-sized integer")))
  | .other k _ => q = .error (.exc "TypeError" (cs "cannot convert '" ++ cut 200 k ++ cs "' object to bytes"))
theorem bytesOf_iff {i : Src} {q : Res (List Nat)} : BytesOfAt i q ↔ q = toB i := by
  unfold BytesOfAt toB; cases i with
  | view v => cases v <;> exact Iff.rfl
  | mmap v => cases v <;> exact Iff.rfl
  | int b n =>
    simp only [Pun.maxN]; split <;> rename_i h
    · by_cases g : n < -9223372036854775807 - 1 <;> simp only [g, ite_true, ite_false]
      · exact ⟨fun k => k.2.2 (by omega), fun k => ⟨fun _ => by omega, fun _ => by omega, fun _ => k⟩⟩
      · exact ⟨fun k => k.2.1 ⟨h, by omega⟩, fun k => ⟨fun _ => by omega, fun _ => k, fun _ => by omega⟩⟩
    · exact ⟨fun k => k.1 (by omega), fun k => ⟨fun _ => k, fun _ => by omega, fun _ => by omega⟩⟩
  | _ => exact Iff.rfl
/-- Codec.decode(input, errors='strict') -/
def DecodeAt (u : Ucd) (a : Src × Option Er) (r : Res (T × Nat)) : Prop :=
  StrictAt (a.2.getD (.str (cs "strict"))) r (TruthAt a.1 r (∀ q, BytesOfAt a.1 q → (∀ e, q = .error e → r = .error e) ∧ ∀ b, q = .ok b → DecodeBytesAt u b r))
theorem decode_law (u : Ucd) : Law (DecodeAt u) fun a => decode u a.1 a.2 := fun ⟨i, e⟩ r => by
  unfold DecodeAt decode; refine strict_iff (truth_iff ?_); simp only [bytesOf_iff, forall_eq]
  cases toB i with
  | error e => exact ⟨fun k => k.1 e rfl, fun k => ⟨fun _ w => by cases w; exact k, fun _ w => (nomatch w)⟩⟩
  | ok b => exact ⟨fun k => decodeBytes_iff.1 (k.2 b rfl), fun k => ⟨fun _ w => (nomatch w), fun _ w => by cases w; exact decodeBytes_iff.2 k⟩⟩

/-! ### The incremental codecs -/
/-- The labels that are converted now, and the dot behind them: an empty last one stands for a dot; another last one is kept for the next call unless final is true, and the dot before it is written now. -/
def CutInc (L : List (List Nat)) (final : Bool) (L' : List (List Nat)) (d : List Nat) : Prop :=
  (L.getLast? = some [] → L' = L.dropLast ∧ d = [46]) ∧ (L.getLast? ≠ some [] → (final = true → L' = L ∧ d = []) ∧ (final = false → L' = L.dropLast ∧ (L' = [] → d = []) ∧ (L' ≠ [] → d = [46])))
theorem cutInc_iff {L L' : List (List Nat)} {f : Bool} {d : List Nat} : CutInc L f L' d ↔ L' = (cutInc L f).1 ∧ d = dot (cutInc L f).2 := by
  unfold CutInc cutInc; split <;> rename_i h
  · simp [h, dot]
  · cases f with
    | true => simp [h, dot]
    | false =>
      simp only [h, false_implies, true_and, not_false_iff, forall_const, ne_eq, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨rfl, a, b⟩; refine ⟨rfl, ?_⟩; by_cases g : L.dropLast = []
        · rw [a g]; simp [g, dot]
        · rw [b g]; simp [g, dot]
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, fun g => by simp [g, dot], fun g => by simp [g, dot]⟩
/-- _buffer_encode(input, errors, final) -/
def BufferEncodeAt (u : Ucd) (a : T × Er × Bool) (r : Res (List Nat × Nat)) : Prop :=
  StrictAt a.2.1 r ((a.1 = [] → r = .ok ([], 0)) ∧ (a.1 ≠ [] → ∀ L d, CutInc (split isDot a.1) a.2.2 L d →
    LoopAt (toASCII u) L (fun i => movedE a.1 (start L i)) (fun R => (List.intercalate [46] R ++ d, lengths L + (L.length - 1) + d.length)) r))
theorem bufferEncode_law (u : Ucd) : Law (BufferEncodeAt u) fun a => bufferEncode u a.1 a.2.1 a.2.2 := fun ⟨t, e, f⟩ r => by
  unfold BufferEncodeAt bufferEncode; refine strict_iff ?_; dsimp only; split <;> rename_i h
  · exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun n => absurd h n⟩⟩
  · rcases hL : cutInc (split isDot t) f with ⟨L, b⟩
    have one : (∀ L' d, CutInc (split isDot t) f L' d → LoopAt (toASCII u) L' (fun i => movedE t (start L' i)) (fun R => (List.intercalate [46] R ++ d, lengths L' + (L'.length - 1) + d.length)) r) ↔
        LoopAt (toASCII u) L (fun i => movedE t (start L i)) (fun R => (List.intercalate [46] R ++ dot b, lengths L + (L.length - 1) + (dot b).length)) r :=
      ⟨fun q => q _ _ (cutInc_iff.2 (by rw [hL]; exact ⟨rfl, rfl⟩)), fun q L' d k => by obtain ⟨rfl, rfl⟩ := cutInc_iff.1 k; rw [hL]; exact q⟩
    rw [one, loop_iff (mv := movedE t) (ent := bump) (ext := (· + ·)) (fin := fun R s => (R.foldl glue [] ++ dot b, s + (dot b).length))]
    · simp only [h, false_implies, true_and, not_false_iff, forall_const, ne_eq, bind, Except.bind, pure, Except.pure]; cases eachL (toASCII u) (movedE t) bump (· + ·) L 0 [] <;> rfl
    · intro i l g e; rw [(after_bump0 _ (before_ne g)).2]; have : (L.take i).length = i := List.length_take_of_le (by have := (List.getElem?_eq_some_iff.1 g.1).1; omega)
      simp [start, this]
    · intro R g; rw [glue_join (answers_ne g), (after_bump0 _ (labels_ne g)).1]
/-- The size that _buffer_decode() counts for the labels L: their lengths, and 1 for each label before which something was counted. So the dots behind empty labels at the beginning are left out. -/
def counted (L : List (List Nat)) : Nat := L.foldl (fun s l => (if s = 0 then 0 else s + 1) + l.length) 0
/-- The text and its labels: a text is split at the four dots, and bytes of ASCII at the full stop. -/
def TextOfAt (i : Lab) (r : Res (T × Nat)) (A : T → List (List Nat) → Prop) : Prop := match i with
  | .str t => A t (split isDot t)
  | .bytes b => (Plain b → A b (split isStop b)) ∧ ∀ k, NotPlainAt b k → r = .error (raiseD idna b k (k + 1) asciiR false)
/-- _buffer_decode(input, errors, final) -/
def BufferDecodeAt (u : Ucd) (a : Lab × Er × Bool) (r : Res (T × Nat)) : Prop :=
  StrictAt a.2.1 r ((a.1.len = 0 → r = .ok ([], 0)) ∧ (a.1.len ≠ 0 → TextOfAt a.1 r fun t pieces => ∀ L d, CutInc pieces a.2.2 L d →
    LoopAt (fun l => toUnicode u (.str l)) L (fun i => movedD (slashed t) (counted (L.take i))) (fun R => (List.intercalate [46] R ++ d, counted L + d.length)) r))
theorem bufferDecode_law (u : Ucd) : Law (BufferDecodeAt u) fun a => bufferDecode u a.1 a.2.1 a.2.2 := fun ⟨i, e, f⟩ r => by
  have main : ∀ t pieces, (∀ L d, CutInc pieces f L d → LoopAt (fun l => toUnicode u (.str l)) L (fun i => movedD (slashed t) (counted (L.take i))) (fun R => (List.intercalate [46] R ++ d, counted L + d.length)) r) ↔
      r = (do let (r, s) ← eachL (fun l => toUnicode u (.str l)) (movedD (slashed t)) id (fun s n => bump s + n) (cutInc pieces f).1 0 []; return (joinDot r ++ dot (cutInc pieces f).2, s + (dot (cutInc pieces f).2).length)) := fun t pieces => by
    rcases hL : cutInc pieces f with ⟨L, b⟩
    have one : (∀ L' d, CutInc pieces f L' d → LoopAt (fun l => toUnicode u (.str l)) L' (fun i => movedD (slashed t) (counted (L'.take i))) (fun R => (List.intercalate [46] R ++ d, counted L' + d.length)) r) ↔
        LoopAt (fun l => toUnicode u (.str l)) L (fun i => movedD (slashed t) (counted (L.take i))) (fun R => (List.intercalate [46] R ++ dot b, counted L + (dot b).length)) r :=
      ⟨fun q => q _ _ (cutInc_iff.2 (by rw [hL]; exact ⟨rfl, rfl⟩)), fun q L' d k => by obtain ⟨rfl, rfl⟩ := cutInc_iff.1 k; rw [hL]; exact q⟩
    have cn : ∀ L, counted L = after id (fun s n => bump s + n) 0 L := fun L => by
      unfold counted after; congr 1; funext s l; unfold bump; by_cases h : s = 0 <;> simp [h]
    rw [one, loop_iff (mv := movedD (slashed t)) (ent := id) (ext := fun s n => bump s + n) (fin := fun R s => (joinDot R ++ dot b, s + (dot b).length))]
    · simp only [bind, Except.bind, pure, Except.pure]; cases eachL (fun l => toUnicode u (.str l)) (movedD (slashed t)) id (fun s n => bump s + n) L 0 [] <;> rfl
    · intro i l g e; rw [cn]; rfl
    · intro R g; rw [cn]; rfl
  unfold BufferDecodeAt bufferDecode; refine strict_iff ?_; dsimp only; split <;> rename_i h
  · exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun n => absurd h n⟩⟩
  · simp only [h, false_implies, true_and, not_false_iff, forall_const, ne_eq]; cases i with
    | str t => exact main t _
    | bytes b =>
      unfold TextOfAt; dsimp only; rw [main]; rcases notPlain_or b with p | ⟨n, k, p⟩
      · rw [asciiStr_ok p]; exact ⟨fun q => q.1 p, fun q => ⟨fun _ => q, fun k ⟨c, w⟩ => by have := p c (List.mem_of_getElem? w.1); have := w.2.1; omega⟩⟩
      · have big : ∀ k', NotPlainAt b k' → k' = k := fun k' w => notPlain_one w p
        rw [asciiStr_err p]; by_cases g : -Pun.maxN - 1 ≤ (k : Int) ∧ (k : Int) ≤ Pun.maxN ∧ -Pun.maxN - 1 ≤ (k : Int) + 1 ∧ (k : Int) + 1 ≤ Pun.maxN
        · have a : raiseD (cs "ascii") b k (k + 1) asciiR false = .dec (cs "ascii") b k (k + 1) asciiR false := if_pos g
          rw [a]; exact ⟨fun q => q.2 k p, fun q => ⟨fun w => absurd w n, fun k' w => by rw [big k' w]; exact q⟩⟩
        · have a : ∀ o, raiseD o b k (k + 1) asciiR false = Pun.tooLarge := fun _ => if_neg g
          rw [a]; exact ⟨fun q => (q.2 k p).trans (by rw [a]; rfl), fun q => ⟨fun w => absurd w n, fun k' w => by rw [big k' w, a]; exact q⟩⟩

end PyLean.TextLibs.Idn
