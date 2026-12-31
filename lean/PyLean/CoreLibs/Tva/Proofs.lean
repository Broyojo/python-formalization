import PyLean.CoreLibs.Tva.Laws

/-! Each function of the first part of Objects/typevarobject.c gives what its law says. -/

namespace PyLean.CoreLibs.Tva

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step step_iff make_iff withS_bind bind_last bool_iff pair_iff)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
theorem last {A : Prop} {p : L E S β} (h : A ↔ Gives (p >>= pure) s y) : A ↔ Gives p s y := h.trans bind_last
theorem ok {r : β} : y = (.ok r, s) ↔ Gives (pure r) s y := gives_pure
theorem throw_bind {e : Exc E} {k : α → L E S β} : y = (.error e, s) ↔ Gives (throwX e >>= k) s y := (gives_of_run (r := (.error e, s)) fun _ => rfl).symm
theorem typing_iff {n : String} {a : List O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : TypingAt W n a s y K ↔ Gives (callTyping_ W n a >>= k) s y :=
  bb (ask_iff fun _ _ => bb (ask_iff fun _ _ => ask_iff h))
theorem check_iff [DecidableEq O] {x : O} {m : String} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : CheckAt W x m s y K ↔ Gives (typeCheck_ W x m >>= k) s y := by
  unfold CheckAt typeCheck_; rw [ite_bind]; exact if_iff (pb (h _ _)) (bb (md fun _ _ => typing_iff h))
theorem unpack_iff {x : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : UnpackAt W x s y K ↔ Gives (unpack_ W x >>= k) s y :=
  bb (ask_iff fun _ _ => bb (ask_iff fun _ _ => ask_iff h))
theorem format_iff {args : List O} {k : Int → L E S β} {K : Int → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : FormatAt W args s y K ↔ Gives (format_ W args >>= k) s y := by
  unfold FormatAt format_
  match args with
  | [] => exact (⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans fail_bind
  | _ :: _ :: _ => exact (⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans fail_bind
  | [x] =>
    refine (⟨fun g => g.2 x rfl, fun g => ⟨fun n => absurd rfl n, fun _ e => by cases e; exact g⟩⟩ : _ ↔ _).trans (bb (ask_iff fun n s => ?_))
    by_cases a : n < -2 ^ 63 ∨ 2 ^ 63 - 1 < n
    · rw [if_pos a]; refine Iff.trans ⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun q => by omega, fun q => by omega, fun q => by omega⟩⟩ fail_bind
    · rw [if_neg a]
      by_cases b : 2 ^ 31 - 1 < n
      · rw [if_pos b]; refine Iff.trans ⟨fun g => g.2.1 (by omega), fun g => ⟨fun q => by omega, fun _ => g, fun q => by omega, fun q => by omega⟩⟩ fail_bind
      · rw [if_neg b]
        by_cases c : n < -2 ^ 31
        · rw [if_pos c]; refine Iff.trans ⟨fun g => g.2.2.1 (by omega), fun g => ⟨fun q => by omega, fun q => by omega, fun _ => g, fun q => by omega⟩⟩ fail_bind
        · rw [if_neg c]; exact Iff.trans ⟨fun g => g.2.2.2 (by omega), fun g => ⟨fun q => by omega, fun q => by omega, fun q => by omega, fun _ => g⟩⟩ (pb (h _ _))
/-- The texts behind the first one, each with its comma -/
def tail : List String → String | [] => "" | t :: l => ", " ++ t ++ tail l
theorem commas_eq : ∀ (t : String) (l : List String), commas (t :: l) = t ++ tail l
  | t, [] => by show t = t ++ ""; rw [String.append_empty]
  | t, u :: l => by show t ++ ", " ++ commas (u :: l) = t ++ (", " ++ u ++ tail l); rw [commas_eq u l]; simp only [String.append_assoc]
def put (acc : String) (i : Nat) (ts : List String) : String := acc ++ (if i = 0 then commas ts else tail ts)
theorem put_nil {acc i} : put acc i [] = acc := by unfold put; by_cases h : i = 0 <;> simp [h, commas, tail]
theorem put_cons {acc i t ts} : put acc i (t :: ts) = put ((if 0 < i then acc ++ ", " else acc) ++ t) (i + 1) ts := by
  unfold put; rw [ite_eq_right (Nat.succ_ne_zero i)]; by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_right (by omega), commas_eq, String.append_assoc]
  · rw [ite_eq_right h, ite_eq_left (by omega)]; show acc ++ (", " ++ t ++ tail ts) = _; simp only [String.append_assoc]
theorem texts_iff {k : String → L E S β} {K : String → S → Prop} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (l : List O) (i : Nat) (acc : String) (s : S), TextsAt W l s y (fun ts s => K (put acc i ts) s) ↔ Gives (constTexts_ W l i acc >>= k) s y
  | [], i, acc, s => by show K (put acc i []) s ↔ _; rw [put_nil]; exact pb (h _ _)
  | x :: l, i, acc, s => by
    unfold TextsAt constTexts_; refine bb (ask_iff fun t s => ?_)
    refine Iff.trans ?_ (texts_iff h l (i + 1) _ s)
    rw [show (fun ts s => K (put acc i (t :: ts)) s) = fun ts s => K (put ((if 0 < i then acc ++ ", " else acc) ++ t) (i + 1) ts) s by funext ts s; rw [put_cons]]
theorem texts0 {k : String → L E S β} {K : String → S → Prop} {l : List O} {s : S} (h : ∀ t s, K t s ↔ Gives (k t) s y) : TextsAt W l s y (fun ts s => K ("(" ++ commas ts) s) ↔ Gives (constTexts_ W l 0 "(" >>= k) s y := texts_iff h l 0 "(" s
theorem back_app : ∀ (l m : List O) (s : S), giveBack W (l ++ m) s = giveBack W m (giveBack W l s)
  | [], _, _ => rfl
  | _ :: l, m, _ => back_app l m _
theorem drop_iff {o : Option O} {k : Unit → L E S β} : Gives (dropOpt_ W o >>= k) s y ↔ Gives (k ()) (giveBack W o.toList s) y := by
  cases o with
  | none => exact pure_bind_iff
  | some x => exact step_iff
theorem repr_iff {name : O} {co contra infer : Bool} {y : Res E S O} : ReprAt W name co contra infer s y ↔ Gives (if infer = true then return name
  else make (W.str ((if co = true then "+" else if contra = true then "-" else "~") ++ W.text name s)) : L E S O) s y := by
  refine bf ok ?_
  cases co
  · cases contra
    · exact Iff.trans ⟨fun g => g.2.2 rfl rfl, fun g => ⟨nofun, nofun, fun _ _ => g⟩⟩ ml
    · exact Iff.trans ⟨fun g => g.2.1 rfl rfl, fun g => ⟨nofun, fun _ _ => g, nofun⟩⟩ ml
  · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun⟩⟩ ml
theorem lazy_iff {v ev : Option O} {keep : Option O → S → S} {p : L E S O} {k : O → L E S β} {N : Prop} {K : O → S → Prop} (h0 : N ↔ Gives (p >>= k) s y) (h : ∀ r s, K r s ↔ Gives (k r) s y) : LazyAt W v ev keep s y N K ↔ Gives ((match v with
    | none => (match ev with
      | none => p
      | some e => do
        match ← try_ (W.callNoArgs e) with
        | .error er => do step (keep none); throwX (.out er)
        | .ok v => do step (keep (some v)); return v : L E S O)
    | some v => return v : L E S O) >>= k) s y := by
  unfold LazyAt
  cases v with
  | some v => exact (opt_some rfl).trans (pb (h _ _))
  | none =>
    refine (opt_none rfl).trans ?_
    cases ev with
    | none => exact (opt_none rfl).trans h0
    | some e => exact (opt_some rfl).trans (bb (try_iff (fun e s => bb (sb throw_bind)) fun v s => bb (sb (pb (h _ _)))))
theorem ev_iff {v ev : Option O} {y : Res E S O} : EvaluatorAt W ev v s y ↔ Gives (match ev with
    | none => (match v with | none => return W.none | some v => constAlloc_ W v : L E S O)
    | some e => return e : L E S O) s y := by
  unfold EvaluatorAt
  cases ev with
  | some e => exact (opt_some rfl).trans ok
  | none =>
    refine (opt_none rfl).trans ?_
    cases v with
    | none => exact (opt_none rfl).trans ok
    | some v => exact (opt_some rfl).trans ml
theorem caller_iff {K : O → Prop} : CallerAt W s K ↔ K (caller_ W s) := by
  unfold CallerAt caller_
  rcases h : W.frame s with _ | _ | f
  · exact ⟨fun g => g.2 nofun, fun g => ⟨nofun, fun _ => g⟩⟩
  · exact ⟨fun g => g.2 nofun, fun g => ⟨nofun, fun _ => g⟩⟩
  · dsimp only
    cases e : W.fnModule f s with
    | none => exact ⟨fun g => g.2 fun _ q => (by cases q; exact e), fun g => ⟨fun _ _ q z => (by cases q; rw [e] at z; cases z), fun _ => g⟩⟩
    | some m => exact ⟨fun g => g.1 f m rfl e, fun g => ⟨fun _ _ q z => (by cases q; rw [e] at z; cases z; exact g), fun q => (by have := q f rfl; rw [e] at this; cases this)⟩⟩
theorem alloc_iff {f : S → O × S} {m : Option O} {y : Res E S O} : AllocAt W (f s) m y ↔ Gives (make f >>= fun x => (match m with
    | none => return x
    | some m => (op (W.setAttr x "__module__" m) >>= fun _ => return x) : L E S O)) s y := by
  refine md fun x s => ?_
  cases m with
  | none => exact (opt_none rfl).trans ok
  | some m => exact (opt_some rfl).trans (ask_iff fun _ _ => ok)
theorem variance_iff {co contra infer : Bool} {p : L E S β} {K : Prop} (h : K ↔ Gives p s y) : VarianceAt co contra infer s y K ↔ Gives (if co = true ∧ contra = true then fail "ValueError" "Bivariant types are not supported."
    else if infer = true ∧ (co = true ∨ contra = true) then fail "ValueError" "Variance cannot be specified with infer_variance." else p) s y := if_iff gives_fail (if_iff gives_fail h)
theorem name_iff [DecidableEq O] {f : String} {x : O} {k : Unit → L E S β} {K : Prop} (h : K ↔ Gives (k ()) s y) : NameAt W f x s y K ↔ Gives (name_ W f x >>= k) s y := by
  unfold NameAt name_; refine wb ?_; rw [ite_bind]; refine bf (pb h) ?_
  by_cases e : x = W.none
  · rw [if_pos e, show s!"{f}() argument 'name' must be str, not {"None"}" = f ++ "() argument 'name' must be str, not None" by
      show f ++ "() argument 'name' must be str, not " ++ "None" = _; rw [String.append_assoc]; rfl]
    exact Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd e n⟩⟩ fail_bind
  · rw [if_neg e, show s!"{f}() argument 'name' must be str, not {cut 50 (W.tpName x s)}" = f ++ "() argument 'name' must be str, not " ++ cut 50 (W.tpName x s) from rfl]
    exact Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => absurd n e, fun _ => g⟩⟩ fail_bind
theorem flag_iff {x : Option O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : FlagAt W x s y K ↔ Gives (flag_ W x >>= k) s y := by
  unfold FlagAt flag_
  cases x with
  | none => exact (opt_none rfl).trans (pb (h _ _))
  | some x => exact (opt_some rfl).trans (ask_iff h)
theorem few_iff {al : O} {n i : Int} : FewAt W al n i s y ↔ Gives (op (W.strOf al) >>= fun t => fail "TypeError" s!"Too few arguments for {t}; actual {n}, expected at least {i + 1}") s y := by
  refine ask_iff fun t s => ?_
  rw [show s!"Too few arguments for {t}; actual {n}, expected at least {i + 1}" = "Too few arguments for " ++ t ++ "; actual " ++ toString n ++ ", expected at least " ++ toString (i + 1) by simp [toString, String.append_assoc]]
  exact gives_fail
theorem opt_getD {b : Option O} {d : O} {P : O → Prop} : (∀ b', (b = none → b' = d) → (∀ v, b = some v → b' = v) → P b') ↔ P (b.getD d) := by
  cases b with
  | none => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g b' h _ => by rw [h rfl]; exact g⟩
  | some v => exact ⟨fun g => g _ nofun (fun _ e => by cases e; rfl), fun g b' _ h => by rw [h v rfl]; exact g⟩
theorem defaults {b d : Option O} {b0 d0 : O} {P : O → O → Prop} : (∀ b' d', (b = none → b' = b0) → (∀ v, b = some v → b' = v) → (d = none → d' = d0) → (∀ v, d = some v → d' = v) → P b' d') ↔ P (b.getD b0) (d.getD d0) :=
  Iff.trans ⟨fun g b' h1 h2 d' h3 h4 => g b' d' h1 h2 h3 h4, fun g b' d' h1 h2 h3 h4 => g b' h1 h2 d' h3 h4⟩ (opt_getD (P := fun b' => ∀ d', (d = none → d' = d0) → (∀ v, d = some v → d' = v) → P b' d') |>.trans opt_getD)
theorem newtv_iff [DecidableEq O] {name : O} {l : List O} {b d : O} {co contra infer : Bool} {y : Res E S O} : NewTvAt W name l b d co contra infer s y ↔ Gives (typevarNewImpl_ W name l b d co contra infer) s y := by
  refine variance_iff ?_
  have K : ∀ (b : Option O) (s : S), ((l.length = 1 → y = (.error (.new "TypeError" "A single constraint is not allowed"), s)) ∧ (l = [] → CallerAt W s fun m => AllocAt W (W.newTv ⟨name, b, none, none, none, some d, none, co, contra, infer⟩ s) (some m) y) ∧
      (2 ≤ l.length → (b ≠ none → y = (.error (.new "TypeError" "Constraints cannot be combined with bound=..."), s)) ∧ (b = none → Made (W.newTuple l s) fun c s => CallerAt W s fun m => AllocAt W (W.newTv ⟨name, none, none, some c, none, some d, none, co, contra, infer⟩ s) (some m) y))) ↔
      Gives (if l.length = 1 then fail "TypeError" "A single constraint is not allowed"
        else if l.length = 0 then withS fun s => typevarAlloc_ W name b none none none (some d) co contra infer (some (caller_ W s))
        else if b ≠ none then fail "TypeError" "Constraints cannot be combined with bound=..."
        else do
          let c ← make (W.newTuple l)
          withS fun s => typevarAlloc_ W name b none (some c) none (some d) co contra infer (some (caller_ W s))) s y := by
    intro b s
    match l with
    | [_] => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, fun q => absurd q (show ¬2 ≤ 1 by decide)⟩⟩ gives_fail
    | [] => exact Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨nofun, fun _ => g, fun q => absurd q (by decide : ¬2 ≤ 0)⟩⟩ (w1 (caller_iff.trans alloc_iff))
    | a :: a' :: l =>
      rw [if_neg (by simp : ¬(a :: a' :: l).length = 1), if_neg (by simp : ¬(a :: a' :: l).length = 0)]
      refine Iff.trans ⟨fun g => g.2.2 (by simp), fun g => ⟨fun q => absurd q (by simp), nofun, fun _ => g⟩⟩ ?_
      cases b with
      | some b => rw [if_pos (by simp)]; exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_fail
      | none => rw [if_neg (by simp)]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun q => absurd rfl q, fun _ => g⟩⟩ (md fun c s => w1 (caller_iff.trans alloc_iff))
  dsimp only
  rw [ite_bind]
  refine if_iff (pb (K none s)) ?_
  refine Iff.trans ?_ (bind_bind (m := typeCheck_ W b "Bound must be a type.") (f := fun v => pure (some v))).symm
  exact check_iff fun v s => pb (K (some v) s)
theorem newps_iff {type name b d : O} {co contra infer : Bool} {y : Res E S O} {p : O → L E S O} (h : ∀ m s, AllocAt W (W.newPs type ⟨name, some b, some d, none, co, contra, infer⟩ s) (some m) y ↔ Gives (p m) s y) : NewPsAt W type name b d co contra infer s y ↔
    Gives (if co = true ∧ contra = true then fail "ValueError" "Bivariant types are not supported."
      else if infer = true ∧ (co = true ∨ contra = true) then fail "ValueError" "Variance cannot be specified with infer_variance." else withS fun s => p (caller_ W s)) s y := variance_iff (w1 (caller_iff.trans (h _ _)))
theorem has_iff [DecidableEq O] {ev v : Option O} {a b : L E S β} {A B : Prop} (h1 : A ↔ Gives a s y) (h2 : B ↔ Gives b s y) :
    ((ev = none ∧ (v = none ∨ v = some W.noDefault) → A) ∧ (¬(ev = none ∧ (v = none ∨ v = some W.noDefault)) → B)) ↔ Gives (if ev ≠ none ∨ (v ≠ some W.noDefault ∧ v ≠ none) then b else a) s y := by
  refine Iff.trans And.comm (Iff.trans ?_ (if_iff h2 h1))
  have e : (ev ≠ none ∨ (v ≠ some W.noDefault ∧ v ≠ none)) ↔ ¬(ev = none ∧ (v = none ∨ v = some W.noDefault)) := by
    constructor
    · rintro (h | ⟨h, g⟩) ⟨a, b⟩
      · exact h a
      · rcases b with b | b
        · exact g b
        · exact h b
    · intro h
      by_cases a : ev = none
      · exact .inr ⟨fun b => h ⟨a, .inr b⟩, fun b => h ⟨a, .inl b⟩⟩
      · exact .inl a
  rw [e, Classical.not_not]
theorem kind_iff [DecidableEq O] {x : O} {P Q R : Prop} {p q1 q2 r : L E S β} (h1 : P ↔ Gives p s y) (h2 : Q ↔ Gives q1 s y) (h3 : Q ↔ Gives q2 s y) (h4 : R ↔ Gives r s y) : KindAt W x s W.typevarType P Q R ↔
    Gives (if W.typeOf x s = W.typevarType then p else if W.typeOf x s = W.paramspecType then q1 else if W.typeOf x s = W.tvtType then q2 else r) s y := by
  refine if_iff h1 ?_
  by_cases a : W.typeOf x s = W.paramspecType
  · rw [if_pos a]; exact Iff.trans ⟨fun g => g.1 (.inl a), fun g => ⟨fun _ => g, fun n => absurd (.inl a) n⟩⟩ h2
  · rw [if_neg a]
    by_cases b : W.typeOf x s = W.tvtType
    · rw [if_pos b]; exact Iff.trans ⟨fun g => g.1 (.inr b), fun g => ⟨fun _ => g, fun n => absurd (.inr b) n⟩⟩ h3
    · rw [if_neg b]; exact Iff.trans ⟨fun g => g.2 (fun q => q.elim a b), fun g => ⟨fun q => q.elim (fun z => absurd z a) (fun z => absurd z b), fun _ => g⟩⟩ h4
theorem other_iff {x : O} : (Ask (W.repr x s) y fun r s => y = (.error (.new "TypeError" ("Expected a type param, got " ++ r)), s)) ↔ Gives (op (W.repr x) >>= fun r => fail "TypeError" s!"Expected a type param, got {r}") s y := by
  refine ask_iff fun r s => ?_
  rw [show s!"Expected a type param, got {r}" = "Expected a type param, got " ++ r by simp [toString]]
  exact gives_fail
end

theorem law : Law fns where
  noDefaultRepr _ _ _ _ := ml
  noDefaultReduce _ _ _ _ := ml
  noDefaultNew W args kw s y := by
    refine Iff.trans and_comm (Iff.trans ?_ (if_iff gives_fail ok))
    have e : (args.length ≠ 0 ∨ kw.length ≠ 0) ↔ ¬(args = [] ∧ kw = []) := by cases args <;> cases kw <;> simp
    rw [e, Classical.not_not]
  constRepr _ _ _ _ := w1 (ask_iff fun _ _ => ml)
  format _ _ _ _ := last (format_iff fun _ _ => ok)
  constCall W c args kw s y := by
    show _ ↔ Gives (constCall_ W c args kw) s y
    unfold constCall_
    have e : kw.length ≠ 0 ↔ kw ≠ [] := by simp
    refine Iff.trans (and_congr_right fun _ => ?_) (ifd (d := kw ≠ []) e gives_fail (format_iff fun n s => w1 (ifd Iff.rfl (bf (texts0 (K := fun t s => Made (W.str (t ++ ")") s) fun r s => y = (.ok r, s)) fun _ _ => ml) (ask_iff fun _ _ => ml)) ok)))
    rw [ne_eq, Classical.not_not]
  constAlloc _ _ _ _ := ml
  callTyping _ _ _ _ _ := last (typing_iff fun _ _ => ok)
  typeCheck _ _ _ _ _ := last (check_iff fun _ _ => ok)
  makeUnion _ _ _ _ _ := md fun _ _ => ask_last
  unpack _ _ _ _ := last (unpack_iff fun _ _ => ok)
  unpackIter _ _ _ _ := unpack_iff fun _ _ => md fun _ _ => ask_last
  typevarDealloc W x s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    simp only [step_iff, drop_iff, back_app]; exact s1
  typevarRepr _ _ _ _ := w1 repr_iff
  typevarBound _ _ _ _ := last (wb (lazy_iff (pb ok) fun _ _ => ok))
  typevarDefault _ _ _ _ := last (wb (lazy_iff (pb ok) fun _ _ => ok))
  typevarConstraints _ _ _ _ := last (wb (lazy_iff (md fun _ _ => ok) fun _ _ => ok))
  typevarEvBound _ _ _ _ := w1 ev_iff
  typevarEvConstraints _ _ _ _ := w1 ev_iff
  typevarEvDefault _ _ _ _ := w1 ev_iff
  typevarAlloc _ _ _ _ _ _ _ _ _ _ _ _ _ := alloc_iff
  typevarNewImpl _ _ _ _ _ _ _ _ _ _ := newtv_iff
  typevarNew _ _ _ _ _ _ _ _ _ _ := name_iff (flag_iff fun _ _ => flag_iff fun _ _ => flag_iff fun _ _ => defaults.trans newtv_iff)
  typevarSubst _ _ _ _ _ := last (typing_iff fun _ _ => ok)
  typevarPrepare W x al args s y := by
    refine ask_iff fun ps s => ask_iff fun i s => ask_iff fun n s => ?_
    dsimp only
    by_cases a : i < n
    · rw [if_pos a]; exact Iff.trans ⟨fun g => g.1 a, fun g => ⟨fun _ => g, fun q => by omega, fun q => by omega⟩⟩ ok
    · rw [if_neg a]
      by_cases b : i = n
      · rw [if_pos b]
        refine Iff.trans ⟨fun g => g.2.2 b, fun g => ⟨fun q => by omega, fun q => by omega, fun _ => g⟩⟩ ?_
        refine wb (lazy_iff (pb ?_) fun d s => ?_)
        · rw [if_neg (by simp)]; exact few_iff
        · exact Iff.trans and_comm (if_iff (md fun _ _ => ask_last) few_iff |> Iff.trans (by rw [ne_eq, Classical.not_not]))
      · rw [if_neg b]; exact Iff.trans ⟨fun g => g.2.1 (by omega), fun g => ⟨fun q => by omega, fun _ => g, fun q => by omega⟩⟩ few_iff
  typevarReduce _ _ _ _ := w1 ok
  typevarHasDefault _ _ _ _ := w1 (has_iff ok ok)
  typevarMro _ _ _ _ _ := gives_fail
  attrDealloc W x s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    simp only [step_iff]; exact s1
  attrCompare W a b c s y := by
    refine w1 ?_
    by_cases h : W.typeOf a s = W.typeOf b s
    · rw [if_neg (Classical.not_not.2 h)]
      cases c <;> simp only [h, true_and, reduceCtorEq, or_true, true_or, or_false, not_true, not_false_eq_true, ne_eq, and_true, and_false, if_true, if_false, forall_const, false_implies, true_implies, imp_self] <;> first | exact ask_last | exact ok
    · rw [if_pos h]; exact Iff.trans ⟨fun g => g.2 fun q => h q.1, fun g => ⟨fun q => absurd q.1 h, fun _ => g⟩⟩ ok
  attrNew _ _ _ _ _ := ml
  argsRepr _ _ _ _ := w1 (if_iff ml (ask_iff fun _ _ => ml))
  argsNew _ _ _ _ _ := ml
  argsMro _ _ _ _ _ := gives_fail
  kwargsRepr _ _ _ _ := w1 (if_iff ml (ask_iff fun _ _ => ml))
  kwargsNew _ _ _ _ _ := ml
  kwargsMro _ _ _ _ _ := gives_fail
  paramspecDealloc W x s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    simp only [step_iff, drop_iff, back_app]; exact s1
  paramspecRepr _ _ _ _ := w1 repr_iff
  paramspecArgs _ _ _ _ := ml
  paramspecKwargs _ _ _ _ := ml
  paramspecDefault _ _ _ _ := last (wb (lazy_iff (pb ok) fun _ _ => ok))
  paramspecEvDefault _ _ _ _ := w1 ev_iff
  paramspecAlloc _ _ _ _ _ _ _ _ _ _ := alloc_iff
  paramspecNewImpl _ _ _ _ _ _ _ _ _ := newps_iff fun _ _ => alloc_iff
  paramspecNew _ _ _ _ _ _ _ _ _ := name_iff (flag_iff fun _ _ => flag_iff fun _ _ => flag_iff fun _ _ => defaults.trans (newps_iff fun _ _ => alloc_iff))
  paramspecSubst _ _ _ _ _ := last (typing_iff fun _ _ => ok)
  paramspecPrepare _ _ _ _ _ _ := last (typing_iff fun _ _ => ok)
  paramspecReduce _ _ _ _ := w1 ok
  paramspecHasDefault _ _ _ _ := w1 (has_iff ok ok)
  paramspecMro _ _ _ _ _ := gives_fail
  tvtDealloc W x s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    simp only [step_iff, drop_iff, back_app]; exact s1
  tvtRepr _ _ _ _ := w1 repr_iff
  tvtAlloc _ _ _ _ _ _ _ _ _ _ := alloc_iff
  tvtImpl _ _ _ _ _ _ _ _ _ := newps_iff fun _ _ => alloc_iff
  tvtNew _ _ _ _ _ _ _ _ _ := name_iff (flag_iff fun _ _ => flag_iff fun _ _ => flag_iff fun _ _ => defaults.trans (newps_iff fun _ _ => alloc_iff))
  tvtSubst _ _ _ _ _ := gives_fail
  tvtPrepare _ _ _ _ _ _ := last (typing_iff fun _ _ => ok)
  tvtReduce _ _ _ _ := w1 ok
  tvtHasDefault _ _ _ _ := w1 (has_iff ok ok)
  tvtMro _ _ _ _ _ := gives_fail
  tvtDefault _ _ _ _ := last (wb (lazy_iff (pb ok) fun _ _ => ok))
  tvtEvDefault _ _ _ _ := w1 ev_iff
  makeTypevar _ _ _ _ _ _ := Iff.trans (md fun _ _ => ok) Iff.rfl
  makeParamspec _ _ _ _ := Iff.trans (md fun _ _ => ok) Iff.rfl
  makeTvt _ _ _ _ := Iff.trans (md fun _ _ => ok) Iff.rfl
  paramDefault _ _ _ _ := w1 (kind_iff (last (wb (lazy_iff (pb ok) fun _ _ => ok))) (last (wb (lazy_iff (pb ok) fun _ _ => ok))) (last (wb (lazy_iff (pb ok) fun _ _ => ok))) other_iff)
  setDefault _ _ _ _ _ := w1 (kind_iff (sb ok) (sb ok) (sb ok) other_iff)
  caller _ _ := caller_iff.2 rfl

end PyLean.CoreLibs.Tva
