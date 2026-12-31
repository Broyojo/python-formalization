import PyLean.CoreLibs.Gal.Buf

/-! Each function of Objects/genericaliasobject.c gives what its law says. -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step step_iff make_iff withS_bind bind_last bool_iff pair_iff)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
/-- An optional answer, looked at by the function -/
theorem oi {v : Option α} {K0 : Prop} {K1 : α → Prop} {p : L E S β} {q : α → L E S β} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : Opt v K0 K1 ↔ Gives (match v with | none => p | some a => q a) s y := opt_iff h1 h2
theorem md {f : S → α × S} {k : α → L E S β} {K : α → S → Prop} (h : ∀ a s, K a s ↔ Gives (k a) s y) : Made (f s) K ↔ Gives (make f >>= k) s y := (pair_iff (A := K) (h _ _)).trans make_iff.symm
theorem ml {f : S → β × S} : Made (f s) (fun r s => y = (.ok r, s)) ↔ Gives (make f) s y := (pair_iff (A := fun r s => y = (.ok r, s)) Iff.rfl).trans make_last
theorem ne_true {b : Bool} : b = false ↔ ¬b = true := by cases b <;> decide
theorem one {A B : Prop} (c : Prop) (h : c) : ((c → A) ∧ (¬c → B)) ↔ A := ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩
variable [DecidableEq O]
theorem name_iff {p : O} {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : NameAt W p s y K ↔ Gives ((op (W.getOpt p "__qualname__") >>= fun q => (match q with
      | none => op (W.repr p)
      | some q => op (W.getOpt p "__module__") >>= fun m => (match m with
        | none => op (W.repr p)
        | some m => if m = W.none then op (W.repr p) else withS fun s => if W.isStr m s = true ∧ W.text m s = "builtins" then op (W.strOf q) else op (W.strOf m) >>= fun a => op (W.strOf q) >>= fun b => pure (a ++ "." ++ b) : L E S String) : L E S String)) >>= k) s y := by
  unfold NameAt; refine bb (ask_iff fun q s => ?_)
  cases q with
  | none => exact (opt_none rfl).trans (ask_iff h)
  | some q =>
    refine (opt_some rfl).trans (bb (ask_iff fun m s => ?_))
    cases m with
    | none => exact (opt_none rfl).trans (ask_iff h)
    | some m =>
      refine (opt_some rfl).trans ?_
      dsimp only; rw [ite_bind]
      refine if_iff (ask_iff h) (wb ?_); rw [ite_bind]
      exact if_iff (ask_iff h) (bb (ask_iff fun a s => bb (ask_iff fun b s => pb (h _ _))))
theorem text_iff {p : O} {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : TextAt W p s y K ↔ Gives (typeRepr_ W p >>= k) s y := by
  unfold TextAt typeRepr_; rw [ite_bind]; refine if_iff (pb (h _ _)) ?_; rw [ite_bind]; refine if_iff (pb (h _ _)) (bb (ask_iff fun o s => bb ?_)); rw [ite_bind]
  cases o with
  | false =>
    rw [ite_eq_right (by decide)]
    exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans (pb (name_iff h))
  | true =>
    rw [ite_eq_left rfl]
    refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ _).trans (ask_iff fun a s => ?_)
    cases a with
    | false => exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans (name_iff h)
    | true => exact (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ _).trans (ask_iff h)
/-- The texts behind the first one, each with its comma -/
def tail : List String → String | [] => "" | t :: l => ", " ++ t ++ tail l
theorem commas_eq : ∀ (t : String) (l : List String), commas (t :: l) = t ++ tail l
  | t, [] => by show t = t ++ ""; rw [String.append_empty]
  | t, u :: l => by show t ++ ", " ++ commas (u :: l) = t ++ (", " ++ u ++ tail l); rw [commas_eq u l]; simp only [String.append_assoc]
/-- What the writer has behind these texts from number i on -/
def put (acc : String) (i : Nat) (ts : List String) : String := acc ++ (if i = 0 then commas ts else tail ts)
theorem put_nil {acc i} : put acc i [] = acc := by unfold put; by_cases h : i = 0 <;> simp [h, commas, tail]
theorem put_cons {acc i t ts} : put acc i (t :: ts) = put ((if 0 < i then acc ++ ", " else acc) ++ t) (i + 1) ts := by
  unfold put; rw [ite_eq_right (Nat.succ_ne_zero i)]; by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_right (by omega), commas_eq, String.append_assoc]
  · rw [ite_eq_right h, ite_eq_left (by omega)]; show acc ++ (", " ++ t ++ tail ts) = _; simp only [String.append_assoc]
theorem items_iff {p : O} {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (n i : Nat) (acc : String) (s : S), ItemsAt W p n i s y (fun ts s => K (put acc i ts) s) ↔ Gives (listTexts_ W p n i acc >>= k) s y
  | 0, i, acc, s => by show K (put acc i []) s ↔ _; rw [put_nil]; exact pb (h _ _)
  | n + 1, i, acc, s => by
    unfold ItemsAt listTexts_; refine wb ?_
    cases (W.items p s)[i]? with
    | none => exact (opt_none rfl).trans fail_bind
    | some x =>
      refine (opt_some rfl).trans (bb (text_iff fun t s => ?_))
      refine Iff.trans ?_ (items_iff h n (i + 1) _ s)
      rw [show (fun ts s => K (put acc i (t :: ts)) s) = fun ts s => K (put ((if 0 < i then acc ++ ", " else acc) ++ t) (i + 1) ts) s by funext ts s; rw [put_cons]]
theorem list_iff {p : O} {acc : String} {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ItemsAt W p (W.items p s).length 0 s y (fun ts s => K (acc ++ "[" ++ commas ts ++ "]") s) ↔ Gives (reprList_ W p acc >>= k) s y := by
  unfold reprList_; exact wb (bb (items_iff (K := fun t s => K (t ++ "]") s) (fun t s => pb (h _ _)) _ 0 (acc ++ "[") s))
theorem args_iff {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (l : List O) (i : Nat) (acc : String) (s : S), ArgsAt W l s y (fun ts s => K (put acc i ts) s) ↔ Gives (argTexts_ W l i acc >>= k) s y
  | [], i, acc, s => by show K (put acc i []) s ↔ _; rw [put_nil]; exact pb (h _ _)
  | p :: l, i, acc, s => by
    unfold ArgsAt argTexts_ ArgAt; dsimp only; refine bb (wb ?_); rw [ite_bind]
    have next : ∀ t s, ArgsAt W l s y (fun ts s => K (put acc i (t :: ts)) s) ↔ Gives (argTexts_ W l (i + 1) ((if 0 < i then acc ++ ", " else acc) ++ t) >>= k) s y := fun t s => by
      rw [← args_iff h l (i + 1) _ s, show (fun ts s => K (put acc i (t :: ts)) s) = fun ts s => K (put ((if 0 < i then acc ++ ", " else acc) ++ t) (i + 1) ts) s by funext ts s; rw [put_cons]]
    refine bf ?_ (bb (text_iff fun t s => pb (next t s)))
    refine Iff.trans ?_ (list_iff (K := fun t s => Gives (argTexts_ W l (i + 1) t >>= k) s y) fun _ _ => Iff.rfl)
    rw [show (fun ts s => ArgsAt W l s y fun ts_1 s => K (put acc i (("[" ++ commas ts ++ "]") :: ts_1)) s) = fun ts s => Gives (argTexts_ W l (i + 1) ((if 0 < i then acc ++ ", " else acc) ++ "[" ++ commas ts ++ "]") >>= k) s y by
      funext ts s; rw [next]; simp only [String.append_assoc]]
omit [DecidableEq O] in
theorem args_len {l : List O} : ∀ {s : S} {K : List String → S → Prop} [DecidableEq O], ArgsAt W l s y K ↔ ArgsAt W l s y fun ts s => ts.length = l.length → K ts s := by
  suffices ∀ (l : List O) [DecidableEq O] (s : S) (K K' : List String → S → Prop), (∀ ts s, ts.length = l.length → (K ts s ↔ K' ts s)) → (ArgsAt W l s y K ↔ ArgsAt W l s y K') by
    intro s K _; exact this l s _ _ fun ts s e => ⟨fun g _ => g, fun g => g e⟩
  intro l _
  have ask : ∀ {γ : Type} {r : Except E γ × S} {K K' : γ → S → Prop}, (∀ a s, K a s ↔ K' a s) → (Ask r y K ↔ Ask r y K') := fun {γ r K K'} h => by rcases r with ⟨_ | a, s⟩; exact Iff.rfl; exact h a s
  have opt : ∀ {γ : Type} {o : Option γ} {A A' : Prop} {K K' : γ → Prop}, (A ↔ A') → (∀ a, K a ↔ K' a) → (Opt o A K ↔ Opt o A' K') := fun h g => and_congr (imp_congr Iff.rfl h) (forall_congr' fun a => imp_congr Iff.rfl (g a))
  have nm : ∀ (p : O) (s : S) (K K' : String → S → Prop), (∀ t s, K t s ↔ K' t s) → (NameAt W p s y K ↔ NameAt W p s y K') := fun p s K K' h => ask fun q s => opt (ask h) fun q => ask fun m s => opt (ask h) fun m =>
    and_congr (imp_congr Iff.rfl (ask h)) (imp_congr Iff.rfl (and_congr (imp_congr Iff.rfl (ask h)) (imp_congr Iff.rfl (ask fun a s => ask fun b s => h _ _))))
  have tx : ∀ (p : O) (s : S) (K K' : String → S → Prop), (∀ t s, K t s ↔ K' t s) → (TextAt W p s y K ↔ TextAt W p s y K') := fun p s K K' h => and_congr (imp_congr Iff.rfl (h _ _)) (imp_congr Iff.rfl (and_congr (imp_congr Iff.rfl (h _ _)) (imp_congr Iff.rfl
    (ask fun o s => and_congr (imp_congr Iff.rfl (nm _ _ _ _ h)) (imp_congr Iff.rfl (ask fun a s => and_congr (imp_congr Iff.rfl (nm _ _ _ _ h)) (imp_congr Iff.rfl (ask h))))))))
  have it : ∀ (p : O) (n i : Nat) (s : S) (K K' : List String → S → Prop), (∀ t s, K t s ↔ K' t s) → (ItemsAt W p n i s y K ↔ ItemsAt W p n i s y K') := by
    intro p n; induction n with
    | zero => exact fun i s K K' h => h _ _
    | succ n ih => exact fun i s K K' h => opt Iff.rfl fun x => tx _ _ _ _ fun t s => ih _ _ _ _ fun ts s => h _ _
  induction l with
  | nil => exact fun s K K' h => h _ _ rfl
  | cons p l ih =>
    intro s K K' h
    have next : ∀ t s, (ArgsAt W l s y fun ts s => K (t :: ts) s) ↔ ArgsAt W l s y fun ts s => K' (t :: ts) s := fun t s => ih _ _ _ fun ts s e => h _ _ (by simp [e])
    exact and_congr (imp_congr Iff.rfl (it _ _ _ _ _ _ fun t s => next _ _)) (imp_congr Iff.rfl (tx _ _ _ _ fun t s => next _ _))

/-! ### _Py_make_parameters() -/
omit [DecidableEq O] in
theorem seal_eq {l : List O} : seal_ W (l.map some) = make (W.newTuple l) := by
  have : (l.map some).mapM (id : Option O → Option O) = some l := by induction l with | nil => rfl | cons x l ih => simp [List.mapM_cons, ih]
  unfold seal_; rw [this]
omit [DecidableEq O] in
theorem seal_iff {l : List O} {y : Res E S O} : Made (W.newTuple l s) (fun p s => y = (.ok p, s)) ↔ Gives (seal_ W (l.map some)) s y := by
  rw [seal_eq]; exact ml
omit [DecidableEq O] in
theorem seq_iff {a : O} {k : List O → L E S β} {K : List O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : SeqAt W a s y K ↔ Gives ((withS fun s => (if W.isList a s = true then op (W.seq a) else pure (W.items a s) : L E S (List O))) >>= k) s y := by
  unfold SeqAt; refine wb ?_; rw [ite_bind]; exact bf (ask_iff h) (pb (h _ _))
theorem fresh_one {acc : List O} {x : O} : fresh acc [x] = if x ∈ acc then acc else acc ++ [x] := rfl
theorem find_iff {R : O → S → Res E S O → Prop} {p : O → L E S O} (r : ∀ a s y, R a s y ↔ Gives (p a) s y) {k : Buf O × Nat → L E S β} {K : List O → S → Prop} (h : ∀ acc f s, K acc s ↔ Gives (k (B acc f, acc.length)) s y) :
    ∀ (l acc : List O) (f i : Nat) (s : S), l.length ≤ f → i + l.length ≤ acc.length + f → (FindAt W R l acc s y K ↔ Gives (findParams_ W p l i (B acc f) acc.length >>= k) s y)
  | [], acc, f, i, s, _, _ => pb (h _ _ _)
  | t :: l, acc, f, i, s, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have skip : ∀ s, FindAt W R l acc s y K ↔ Gives (findParams_ W p l (i + 1) (B acc f) acc.length >>= k) s y := fun s => find_iff r h l acc f (i + 1) s (by omega) (by omega)
    have sub : ∀ q s, ((W.isTuple q s = true → FindAt W R l (fresh acc (W.items q s)) s y K) ∧ (W.isTuple q s = false → FindAt W R l acc s y K)) ↔ Gives ((withS fun s => if W.isTuple q s = true then
            let len2 := (W.items q s).length
            let needed : Int := (len2 : Int) - 1 - ((i : Int) - acc.length)
            let b := if 0 < needed then resize (B acc f) ((B acc f).length + needed.toNat) else (B acc f)
            findParams_ W p l (i + 1) (addAll_ b acc.length (W.items q s)).1 (addAll_ b acc.length (W.items q s)).2
          else findParams_ W p l (i + 1) (B acc f) acc.length) >>= k) s y := fun q s => by
      refine wb ?_; rw [ite_bind]; refine bf ?_ (skip s); dsimp only
      have fl := fresh_len (l := W.items q s) (acc := acc)
      by_cases n : 0 < ((W.items q s).length : Int) - 1 - ((i : Int) - acc.length)
      · rw [ite_eq_left n, resize_grow, addAll_B (by omega)]; exact find_iff r h l _ _ (i + 1) s (by omega) (by omega)
      · rw [ite_eq_right n, addAll_B (by omega)]; exact find_iff r h l _ _ (i + 1) s (by omega) (by omega)
    unfold FindAt findParams_; refine wb ?_; rw [ite_bind]; refine bf (skip s) (bb (ask_iff fun q s => ?_)); rw [ite_bind]; refine bf ?_ (bb (ask_iff fun q s => bb (wb ?_)))
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [fresh_one]; by_cases m : t ∈ acc
      · rw [ite_eq_left m, add_B' m]; exact find_iff r h l acc (g + 1) (i + 1) s (by omega) (by omega)
      · rw [ite_eq_right m, add_B m, show acc.length + 1 = (acc ++ [t]).length by simp]; exact find_iff r h l (acc ++ [t]) g (i + 1) s (by omega) (by simp; omega)
    · rw [ite_bind]; refine if_iff (bb (behind_iff (r t s) fun q s => pb (sub q s))) (pb ?_)
      cases q with
      | none => exact (opt_none rfl).trans (skip s)
      | some q => exact (opt_some rfl).trans (sub q s)
theorem makeBody_iff (R : Nat × O → S → Res E S O → Prop) (p : Nat × O → L E S O) (r : ∀ a s y, R a s y ↔ Gives (p a) s y) (a : Nat × O) (s : S) (y : Res E S O) : MakeAt W R a s y ↔ Gives (makeBody W p a) s y := by
  unfold MakeAt makeBody; refine ask_iff fun _ s => seq_iff fun l s => ?_
  rw [buf_B]; refine find_iff (fun t => r _) (fun acc f s => ?_) l [] l.length 0 s (Nat.le_refl _) (by simp)
  refine seal_iff.trans ?_; dsimp only; rw [B_length]
  by_cases q : f = 0
  · subst q; rw [ite_eq_right (by omega), B_zero]
  · rw [ite_eq_left (by omega), resize_cut]
theorem make_rec {d : Nat} {a : O} {y : Res E S O} : Rec (MakeAt W) (d, a) s y ↔ Gives (makeParams_ W d a) s y := rec_iff makeBody_iff

/-! ### _Py_subs_parameters() -/
theorem pick_iff {ps vs : List O} (e : ps.length = vs.length) {k : Buf O → L E S β} : ∀ (l acc : List O) (f : Nat), Gives (pick_ W ps vs l (B acc (f + l.length)) acc.length >>= k) s y ↔ Gives (k (B (acc ++ picked W ps vs s l) f)) s y
  | [], acc, f => by unfold pick_ picked; rw [List.append_nil]; exact pure_bind_iff
  | x :: l, acc, f => by
    unfold pick_ picked; refine withS_bind.trans ?_; dsimp only
    rw [show f + (x :: l).length = f + l.length + 1 by simp; omega]
    have one : ∀ v, Gives (pick_ W ps vs l ((B acc (f + l.length + 1)).set acc.length (some v)) (acc.length + 1) >>= k) s y ↔ Gives (k (B (acc ++ ([v] ++ picked W ps vs s l)) f)) s y := fun v => by
      rw [B_set, show acc.length + 1 = (acc ++ [v]).length by simp, pick_iff e l (acc ++ [v]) f, List.append_assoc]
    by_cases m : x ∈ ps
    · obtain ⟨b1, b2⟩ := bound_index (d := W.none) e m
      have i0 := index_ps.2 m
      rw [b1, ite_eq_left i0, b2]; dsimp only
      by_cases c : W.hasIter x s = true ∧ W.isTuple (vs.getD (tupleIndex_ (ps.map some) ps.length x).toNat W.none) s = true
      · rw [ite_eq_left ⟨i0, c⟩, ite_eq_left c]; unfold extend_; rw [extend_B]
        refine bind_bind.trans (pure_bind_iff.trans ?_)
        have := pick_iff (k := k) e l (acc ++ W.items (vs.getD (tupleIndex_ (ps.map some) ps.length x).toNat W.none) s) f
        rw [List.length_append, List.append_assoc] at this; exact this
      · rw [ite_eq_right fun g => c g.2, ite_eq_right c]; exact one _
    · have i0 : ¬(0 : Int) ≤ tupleIndex_ (ps.map some) ps.length x := by rw [index_ps.1 m]; decide
      rw [(bound_none e).2 m, ite_eq_right fun g => i0 g.1, ite_eq_right i0]; exact one x
theorem tvars_iff {ps vs : List O} (e : ps.length = vs.length) {x : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : TvarsAt W ps vs x s y K ↔ Gives (subsTvars_ W x ps vs >>= k) s y := by
  unfold TvarsAt subsTvars_; refine bb (ask_iff fun p s => ?_)
  cases p with
  | none => exact (opt_none rfl).trans (pb (h _ _))
  | some p =>
    refine (opt_some rfl).trans (wb ?_); rw [ite_bind]; refine ifd (by rw [Ne, List.length_eq_zero_iff]) ?_ (pb (h _ _))
    refine bb ?_; rw [buf_B]
    have := pick_iff (W := W) (s := s) (y := y) (k := fun b => (seal_ W b >>= fun t => op (W.getItem x t)) >>= k) e (W.items p s) [] 0
    rw [Nat.zero_add, List.nil_append, B_zero] at this
    refine Iff.trans ?_ this.symm; rw [seal_eq]; exact bb (md fun _ _ => ask_iff h)
omit [DecidableEq O] in
theorem unpacked_iff {x : O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : UnpackedAt W x s y K ↔ Gives (isUnpacked_ W x >>= k) s y := by
  unfold UnpackedAt isUnpacked_; refine wb ?_; rw [ite_bind]; refine bf (pb (h _ _)) (bb (ask_iff fun t s => ?_))
  cases t with
  | none => exact (opt_none rfl).trans (pb (h _ _))
  | some t => exact (opt_some rfl).trans (ask_iff h)
theorem tupleArgs_iff {x : O} {k : Option O → L E S β} {K : Option O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : TupleArgsAt W x s y K ↔ Gives (unpackedArgs_ W x >>= k) s y := by
  unfold TupleArgsAt unpackedArgs_; refine wb ?_; rw [ite_bind]; refine if_iff (pb (h _ _)) (bb (ask_iff fun r s => ?_))
  cases r with
  | none => exact (opt_none rfl).trans (pb (h _ _))
  | some r => refine (opt_some rfl).trans ?_; dsimp only; rw [ite_bind]; exact if_iff (pb (h _ _)) (pb (h _ _))
theorem flat_iff {k : List O → L E S β} {K : List O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (l acc : List O) (s : S), FlatAt W l acc s y K ↔ Gives (flat_ W l acc >>= k) s y
  | [], _, _ => pb (h _ _)
  | x :: l, acc, s => by
    unfold FlatAt flat_; refine wb ?_; rw [ite_bind]; refine bf (flat_iff h l _ s) (bb (tupleArgs_iff fun r s => ?_))
    cases r with
    | none => exact (opt_none rfl).trans (flat_iff h l _ s)
    | some r => refine (opt_some rfl).trans (wb ?_); rw [ite_bind]; exact if_iff (bb (ask_iff fun m s => flat_iff h l _ s)) (flat_iff h l _ s)
omit [DecidableEq O] in
theorem given_eq {i : O} {P : List O → Prop} : GivenAt W i s P ↔ P (if W.isTuple i s = true then W.items i s else [i]) := by
  unfold GivenAt; cases W.isTuple i s
  · exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
theorem unpack_iff {i : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : UnpackAt W i s y K ↔ Gives (unpackArgs_ W i >>= k) s y := by
  unfold UnpackAt unpackArgs_; rw [given_eq]; exact wb (bb (flat_iff (K := fun l s => Made (W.newTuple l s) K) (fun l s => md h) _ _ _))
theorem prep_iff {self : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (l : List O) (i : O) (s : S), PrepAt W self l i s y K ↔ Gives (prepare_ W self l i >>= k) s y
  | [], _, _ => pb (h _ _)
  | p :: l, i, s => by
    unfold PrepAt prepare_; refine bb (ask_iff fun f s => ?_)
    cases f with
    | none => exact (opt_none rfl).trans (prep_iff h l _ _)
    | some f =>
      refine (opt_some rfl).trans ?_; dsimp only; rw [ite_bind]; refine if_iff (prep_iff h l _ _) (bb (wb ?_)); rw [ite_bind]
      exact bf (pb (bb (ask_iff fun _ _ => prep_iff h l _ _))) (md fun _ _ => bb (ask_iff fun _ _ => prep_iff h l _ _))
theorem value_iff {ps vs : List O} (e : ps.length = vs.length) {x : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ValueAt W ps vs x s y K ↔ Gives (value_ W ps vs x >>= k) s y := by
  unfold ValueAt value_; refine bb (ask_iff fun f s => ?_)
  cases f with
  | none => exact (opt_none rfl).trans (tvars_iff e h)
  | some f =>
    refine (opt_some rfl).trans ?_; dsimp only; rw [ite_bind]
    by_cases m : x ∈ ps
    · have := index_ps.2 m
      rw [ite_eq_right (by omega)]; exact (opt_some (bound_index (d := W.none) e m).1).trans (ask_iff h)
    · rw [ite_eq_left (by rw [index_ps.1 m]; decide)]; exact (opt_none ((bound_none e).2 m)).trans (bb (ask_iff fun _ _ => fail_bind))
theorem repl_iff {R : O → S → Res E S O → Prop} {p : O → L E S O} (r : ∀ a s y, R a s y ↔ Gives (p a) s y) {ps vs : List O} (e : ps.length = vs.length) {k : Buf O → L E S β} {K : List O → S → Prop} (h : ∀ acc s, K acc s ↔ Gives (k (acc.map some)) s y) :
    ∀ (l acc : List O) (s : S), ReplAt W R ps vs l acc s y K ↔ Gives (replace_ W p ps vs l (B acc l.length) acc.length >>= k) s y
  | [], acc, s => pb (by rw [List.length_nil, B_zero]; exact h _ _)
  | x :: l, acc, s => by
    have one : ∀ v s, ReplAt W R ps vs l (acc ++ [v]) s y K ↔ Gives (replace_ W p ps vs l ((B acc (l.length + 1)).set acc.length (some v)) (acc.length + 1) >>= k) s y := fun v s => by
      rw [B_set, show acc.length + 1 = (acc ++ [v]).length by simp]; exact repl_iff r e h l _ s
    unfold ReplAt replace_; rw [List.length_cons]; refine wb ?_; rw [ite_bind]; refine bf (one x s) ?_; rw [ite_bind]
    refine if_iff (bb (behind_iff (r x s) fun t s => bb (wb ?_))) (bb (unpacked_iff fun u s => bb (value_iff e fun v s => ?_)))
    · rw [ite_bind]; exact bf (pb (one _ _)) (md fun _ _ => one _ _)
    · rw [ite_bind]
      refine (⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩ : _ ↔ _).trans (bf (wb ?_) (one v s)); rw [ite_bind]
      refine bf' fail_bind (bb ?_); unfold extend_; rw [extend_B]
      have := repl_iff r e h l (acc ++ W.items v s) s
      rw [List.length_append] at this; exact pb this
theorem subsBody_iff {self ps : O} (R : O × O → S → Res E S O → Prop) (p : O × O → L E S O) (r : ∀ a s y, R a s y ↔ Gives (p a) s y) (a : O × O) (s : S) (y : Res E S O) : SubsAt W self ps R a s y ↔ Gives (subsBody W self ps p a) s y := by
  unfold SubsAt subsBody; refine w1 (ifd List.length_eq_zero_iff (ask_iff fun _ _ => gives_fail) ?_)
  dsimp only; generalize W.items ps s = ps; unfold SubsWith
  refine unpack_iff fun i s => prep_iff (fun i s => ?_) _ _ _
  rw [given_eq]; refine w1 ?_
  generalize (if W.isTuple i s = true then W.items i s else [i]) = vs
  by_cases q : vs.length = ps.length
  · rw [ite_eq_right (not_not_intro q)]
    refine (⟨fun g => g.2.2 q, fun g => ⟨fun l => by omega, fun l => by omega, fun _ => g⟩⟩ : _ ↔ _).trans (seq_iff fun l s => ?_)
    rw [buf_B]; exact repl_iff (fun x => r _) q.symm (fun acc s => seal_iff) l [] s
  · rw [ite_eq_left q]; unfold much
    by_cases l : ps.length < vs.length
    · rw [ite_eq_left l]; exact (⟨fun g => g.1 l, fun g => ⟨fun _ => g, fun l => by omega, fun e => absurd e q⟩⟩ : _ ↔ _).trans (ask_iff fun _ _ => gives_fail)
    · rw [ite_eq_right l]; exact (⟨fun g => g.2.1 (by omega), fun g => ⟨fun h => absurd h l, fun _ => g, fun e => absurd e q⟩⟩ : _ ↔ _).trans (ask_iff fun _ _ => gives_fail)
theorem subs_rec {self ps a i : O} {y : Res E S O} : Rec (SubsAt W self ps) (a, i) s y ↔ Gives (subs_ W self a ps i) s y := rec_iff subsBody_iff

/-! ### The type -/
omit [DecidableEq O] in
theorem set_iff {o a : O} {k : Ga O → L E S β} {K : Ga O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : SetAt W o a s K ↔ Gives (setup_ W o a >>= k) s y := by
  unfold SetAt setup_; refine wb (bb ?_); rw [ite_bind]
  exact (⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩ : _ ↔ _).trans (bf' (md fun _ _ => wb (pb (h _ _))) (pb (wb (pb (h _ _)))))
omit [DecidableEq O] in
theorem star_iff {o a : O} {b} {y : Res E S O} : AliasAt W o a b s (fun r s => y = (.ok r, s)) ↔ Gives (genericStar_ W o a b) s y := set_iff fun _ _ => ml
omit [DecidableEq O] in
/-- setup_ga() leaves an alias that is not starred. -/
theorem alias_iff {o a : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : AliasAt W o a false s K ↔ Gives (generic_ W o a >>= k) s y := by
  unfold generic_; refine Iff.trans ?_ (bb (set_iff (K := fun g s => Made (W.newAlias W.aliasType g s) K) fun _ _ => md h))
  exact Iff.rfl
theorem params_iff {a : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ParamsAt W a s y K ↔ Gives (paramsHeld_ W a >>= k) s y := by
  unfold ParamsAt paramsHeld_; refine wb ?_
  cases (W.alias a s).params with
  | none => exact (opt_none rfl).trans (bb (behind_iff (fun _ => make_rec) fun _ _ => bb (sb (pb (h _ _)))))
  | some p => exact (opt_some rfl).trans (pb (h _ _))
omit [DecidableEq O] in
theorem orig_iff {o a : O} {y : Res E S O} : OrigAt W o a s y ↔ Gives (origClass_ W o a) s y := by
  unfold OrigAt origClass_; refine try_iff (fun e s => ?_) fun _ _ => gives_pure
  dsimp only
  refine (⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩ : _ ↔ _).trans (ifc (d := W.matches_ e "AttributeError" = true ∨ W.matches_ e "TypeError" = true) ?_ gives_throw gives_pure)
  cases W.matches_ e "AttributeError" <;> cases W.matches_ e "TypeError" <;> decide
omit [DecidableEq O] in
theorem dir_iff {d : O} {y : Res E S O} : ∀ (l : List String) (s : S), DirAt W d l s y ↔ Gives (dirAdd_ W d l) s y
  | [], _ => gives_pure
  | n :: l, s => by unfold DirAt dirAdd_; exact md fun e s => ask_iff fun r s => bf (dir_iff l s) (sb (dir_iff l _))
theorem eq_iff {a b : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : EqAt W a b s y K ↔ Gives (equal_ W a b >>= k) s y := by
  unfold EqAt equal_ Equal; refine wb ?_; rw [ite_bind]
  refine Iff.trans (and_congr Iff.rfl (imp_congr (by simp) Iff.rfl)) (if_iff (pb (h _ _)) (bb ?_)); rw [ite_bind]
  have next : ∀ r s, ((r = false → K (W.ofBool false) s) ∧ (r = true → Ask (W.richEq (W.alias a s).args (W.alias b s).args s) y K)) ↔ Gives ((if r = false then (pure (W.ofBool false) : L E S O) else withS fun s => op (W.richEq (W.alias a s).args (W.alias b s).args)) >>= k) s y := fun r s => by
    rw [ite_bind]; exact bf' (pb (h _ _)) (wb (ask_iff h))
  exact if_iff (pb (next _ _)) (ask_iff next)
end

theorem law : Law fns where
  typeRepr W p s y := (text_iff fun _ _ => gives_pure).trans bind_last
  reprList W p acc s y := (list_iff fun _ _ => gives_pure).trans bind_last
  repr W a s y := by
    show _ ↔ Gives (repr_ W a) s y; unfold repr_; refine w1 (text_iff fun o s1 => ?_)
    refine Iff.trans ?_ (args_iff (K := fun t s2 => y = (.ok ((if (W.items (W.alias a s).args s).length = 0 then t ++ "()" else t) ++ "]"), s2)) (fun _ _ => gives_pure) _ 0 _ _)
    rw [args_len, args_len (K := fun ts s2 => y = (.ok ((if (W.items (W.alias a s).args s).length = 0 then put _ 0 ts ++ "()" else put _ 0 ts) ++ "]"), s2))]
    have : ∀ (ts : List String) s2, (ts.length = (W.items (W.alias a s).args s).length → y = (.ok ((if (W.alias a s).starred = true then "*" else "") ++ o ++ "[" ++ (if ts = [] then "()" else commas ts) ++ "]"), s2)) =
        (ts.length = (W.items (W.alias a s).args s).length → y = (.ok ((if (W.items (W.alias a s).args s).length = 0 then put ((if (W.alias a s).starred = true then "*" else "") ++ o ++ "[") 0 ts ++ "()" else put ((if (W.alias a s).starred = true then "*" else "") ++ o ++ "[") 0 ts) ++ "]"), s2)) := fun ts s2 => by
      refine propext (imp_congr_right fun e => ?_); rw [← e]
      cases ts with
      | nil => rw [ite_eq_left rfl, ite_eq_left (show ([] : List String).length = 0 from rfl), put_nil]
      | cons t ts => rw [ite_eq_right (show ¬(t :: ts) = [] by simp), ite_eq_right (show ¬(t :: ts).length = 0 by simp)]; rfl
    simp only [this]
  tupleIndex b len x := ⟨index_none, fun _ => index_some⟩
  tupleAdd b len x := ⟨add_new, add_old⟩
  tupleExtend l n src := extend_B
  makeParams _ _ _ _ _ := make_rec
  subsTvars W x ps vs s y e := (tvars_iff e fun _ _ => gives_pure).trans bind_last
  isUnpacked W x s y := (unpacked_iff fun _ _ => gives_pure).trans bind_last
  unpackedArgs W x s y := (tupleArgs_iff fun _ _ => gives_pure).trans bind_last
  unpackArgs W x s y := (unpack_iff fun _ _ => gives_pure).trans bind_last
  subs _ _ _ _ _ _ _ := subs_rec
  getitem W a i s y := params_iff fun p s => behind_iff (fun _ => w1 subs_rec) fun _ _ => w1 star_iff
  hash W a s y := by
    show _ ↔ Gives (hash_ W a) s y; unfold hash_; exact wb (ask_iff fun _ _ => wb (ask_iff fun _ _ => gives_pure))
  origClass _ _ _ _ _ := orig_iff
  call W a args k s y := by show _ ↔ Gives (call_ W a args k) s y; unfold call_; exact wb (ask_iff fun _ _ => orig_iff)
  vectorcall W a args n k s y := by show _ ↔ Gives (vectorcall_ W a args n k) s y; unfold vectorcall_; exact wb (ask_iff fun _ _ => orig_iff)
  getattro W a n s y := by
    show _ ↔ Gives (getattro_ W a n) s y; unfold getattro_; refine w1 ?_
    refine (⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩ : _ ↔ _).trans (ifc ?_ ask_last ask_last)
    unfold attrBlocked attrExceptions; cases W.isStr n s <;> simp [or_assoc, and_assoc]
  compare W a b c s y := by
    show _ ↔ Gives (compare_ W a b c) s y; unfold compare_; refine w1 ?_
    cases i : W.isAlias b s with
    | false => rw [ite_eq_left (.inl rfl)]; exact (⟨fun g => g.1 fun h => (by cases h.1), fun g => ⟨fun _ => g, nofun, nofun⟩⟩ : _ ↔ _).trans gives_pure
    | true =>
      by_cases e : c = .eq
      · subst e; rw [ite_eq_right (by simp), ite_eq_right (by decide)]
        exact (⟨fun g => g.2.1 rfl rfl, fun g => ⟨fun h => absurd ⟨rfl, .inl rfl⟩ h, fun _ _ => g, nofun⟩⟩ : _ ↔ _).trans ((eq_iff fun _ _ => gives_pure).trans bind_last)
      · by_cases n : c = .ne
        · subst n; rw [ite_eq_right (by simp), ite_eq_left rfl]
          exact (⟨fun g => g.2.2 rfl rfl, fun g => ⟨fun h => absurd ⟨rfl, .inr rfl⟩ h, nofun, fun _ _ => g⟩⟩ : _ ↔ _).trans (eq_iff fun _ _ => if_iff gives_pure gives_pure)
        · rw [ite_eq_left (.inr ⟨e, n⟩)]
          exact (⟨fun g => g.1 fun h => h.2.elim e n, fun g => ⟨fun _ => g, fun _ h => absurd h e, fun _ h => absurd h n⟩⟩ : _ ↔ _).trans gives_pure
  mroEntries _ _ _ _ _ := w1 ml
  instancecheck _ _ _ _ _ := gives_fail
  subclasscheck _ _ _ _ _ := gives_fail
  reduce W a s y := by
    show _ ↔ Gives (reduce_ W a) s y; unfold reduce_; refine w1 ?_
    exact (⟨fun g => ⟨g.2, g.1⟩, fun g => ⟨g.2, g.1⟩⟩ : _ ↔ _).trans (bf (alias_iff fun _ _ => md fun _ _ => ask_iff fun _ _ => md fun _ _ => ml) (md fun _ _ => ml))
  dir W a s y := by show _ ↔ Gives (dir_ W a) s y; unfold dir_; exact wb (ask_iff fun _ _ => dir_iff _ _)
  paramsHeld W a s y := (params_iff fun _ _ => gives_pure).trans bind_last
  parameters W a s y := (params_iff fun _ _ => gives_pure).trans bind_last
  tupleArgs W a s y := by show _ ↔ Gives (tupleArgs_ W a) s y; unfold tupleArgs_; exact w1 (if_iff gives_pure gives_pure)
  setup W o a s y := (set_iff fun _ _ => gives_pure).trans bind_last
  new W t a k s y := by
    show _ ↔ Gives (new_ W t a k) s y; unfold new_
    refine Iff.trans ?_ (ifd (d := k ≠ []) (by rw [Ne, List.length_eq_zero_iff]) gives_fail (B := (a.length ≠ 2 → y = (.error (.new "TypeError" s!"GenericAlias expected 2 arguments, got {a.length}"), s)) ∧ ∀ o b, a = [o, b] → SetAt W o b s fun g s => Made (W.newAlias t g s) fun r s => y = (.ok r, s)) ?_)
    · exact and_congr Iff.rfl (imp_congr (by simp) Iff.rfl)
    · rcases a with _ | ⟨o, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · exact (⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_fail
      · exact (⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_fail
      · exact (⟨fun g => g.2 _ _ rfl, fun g => ⟨fun h => absurd rfl h, fun _ _ e => by cases e; exact g⟩⟩ : _ ↔ _).trans (set_iff fun _ _ => ml)
      · exact (⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_fail
  generic W o a s y := (alias_iff fun _ _ => gives_pure).trans bind_last
  iternext W i s y := by
    show _ ↔ Gives (iternext_ W i) s y; unfold iternext_; refine w1 (sb ?_)
    cases W.iter i s with
    | none => exact (opt_none rfl).trans gives_fail
    | some a => exact (opt_some rfl).trans ((⟨fun g => g _ rfl, fun g _ e => by subst e; exact g⟩ : _ ↔ _).trans (w1 star_iff))
  iterReduce W i s y := by
    show _ ↔ Gives (iterReduce_ W i) s y; unfold iterReduce_; refine ask_iff fun f s => w1 ?_
    cases W.iter i s with
    | none => exact (opt_none rfl).trans (md fun _ _ => md fun _ _ => ml)
    | some a => exact (opt_some rfl).trans (pb (md fun _ _ => ml))
  iter _ _ _ _ := ml
  dealloc W a s y := by
    show _ ↔ Gives (dealloc_ W a) s y; unfold dealloc_
    refine (⟨fun g => g _ _ rfl rfl, fun g s1 r e f => by subst e; subst f; exact g⟩ : _ ↔ _).trans (sb (wb (bb (sb (bb (sb ?_))))))
    cases (W.alias a (W.clearWeak a s)).params with
    | none => exact (opt_none rfl).trans (pb s1)
    | some x => exact (opt_some rfl).trans (sb s1)
end PyLean.CoreLibs.Gal
