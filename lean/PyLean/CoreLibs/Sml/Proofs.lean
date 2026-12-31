import PyLean.CoreLibs.Sml.Laws

/-! Each function of the three files gives what its law says. -/

namespace PyLean.CoreLibs.Sml

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Gal (Made md ml oi)

variable {O E S α β : Type} {W : World O E S} {s : S}

/-- An optional answer, the case of an object first -/
theorem io {y : Res E S β} {v : Option α} {K0 : Prop} {K1 : α → Prop} {p : L E S β} {q : α → L E S β} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : Opt v K0 K1 ↔ Gives (match v with | some a => q a | none => p) s y := by
  cases v with
  | none => exact (opt_none rfl).trans h1
  | some a => exact (opt_some rfl).trans (h2 a)
theorem contents_iff {a b : Option O} {c : Cmp} {y : Res E S O} : ContentsAt W a b c s y ↔ Gives (cellCompare_ W a b c) s y := by
  cases a <;> cases b
  · refine Iff.trans ⟨fun g => g.2.1 rfl rfl, fun g => ⟨nofun, fun _ _ => g, nofun, nofun⟩⟩ (gives_pure (a := W.ofBool _) |>.trans ?_)
    cases c <;> exact Iff.rfl
  · refine Iff.trans ⟨fun g => g.2.2.1 _ rfl rfl, fun g => ⟨nofun, nofun, fun _ _ _ => g, nofun⟩⟩ (gives_pure (a := W.ofBool _) |>.trans ?_)
    cases c <;> exact Iff.rfl
  · refine Iff.trans ⟨fun g => g.2.2.2 _ rfl rfl, fun g => ⟨nofun, nofun, nofun, fun _ _ _ => g⟩⟩ (gives_pure (a := W.ofBool _) |>.trans ?_)
    cases c <;> exact Iff.rfl
  · exact Iff.trans ⟨fun g => g.1 _ _ rfl rfl, fun g => ⟨fun _ _ e f => by cases e; cases f; exact g, nofun, nofun, nofun⟩⟩ ask_last
theorem rev_iff [DecidableEq O] {t q : O} {y : Res E S O} : RevAt W t q s y ↔ Gives (revNew_ W t q) s y := by
  refine ask_iff fun m s => io (w1 (bf' gives_fail (ask_iff fun n s => ml))) fun m => if_iff (w1 gives_fail) ask_last
theorem size_iff {q : Option O} {k : Int → L E S β} {K : Int → S → Prop} {y : Res E S β} (h : ∀ n s, K n s ↔ Gives (k n) s y) : SizeAt W q s y K ↔ Gives (sizeN W q >>= k) s y := by
  cases q with
  | none => exact (opt_none rfl).trans fail_bind
  | some q => exact (opt_some rfl).trans (ask_iff h)
theorem put_iff {x d : O} {k : L E S β} {K : S → Prop} {y : Res E S β} (h : ∀ s, K s ↔ Gives k s y) : PutAt W x d s y K ↔ Gives (valid_ W d >>= fun _ => (withS fun s => op (W.update (W.dict x s) d)) >>= fun _ => k) s y := by
  unfold PutAt valid_; refine wb ?_; rw [ite_bind]
  exact bf' fail_bind (pb (wb (ask_iff fun _ s => h s)))
theorem kw_iff {x : O} {k : Option O} {y : Res E S Unit} : KwAt W x k s y ↔ Gives (match k with | none => return () | some k => do valid_ W k; withS fun s => op (W.update (W.dict x s) k) : L E S Unit) s y := by
  refine oi gives_pure fun k => ?_
  unfold PutAt valid_; refine wb ?_; rw [ite_bind]
  exact bf' fail_bind (pb (w1 ask_last))
theorem finally_iff {p : L E S α} {f : S → S} {y : Res E S α} : (∃ r, Gives p s r ∧ y = (r.1, f r.2)) ↔ Gives (finally_ p f) s y := by
  constructor
  · rintro ⟨r, ⟨n, h⟩, rfl⟩; exact ⟨n, show (p.run n s).map _ = _ by rw [h]; rfl⟩
  · rintro ⟨n, h⟩; have h : (p.run n s).map (fun r => (r.1, f r.2)) = some y := h
    cases e : p.run n s with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; exact ⟨r, ⟨n, e⟩, (Option.some.inj h).symm⟩
theorem len_iff {t : String} : t ≠ "" ↔ 0 < t.length := by rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, String.length_eq_zero_iff]
theorem pairs_iff {d : O} {k : List String → L E S β} {K : List String → S → Prop} {y : Res E S β} (h : ∀ t s, K t s ↔ Gives (k t) s y) : ∀ (l : List O) (acc : List String) (s : S), PairsAt W d l s y (fun ts s => K (acc ++ ts) s) ↔ Gives (pairs_ W d l acc >>= k) s y
  | [], acc, s => by show K (acc ++ []) s ↔ _; rw [List.append_nil]; exact pb (h _ _)
  | x :: l, acc, s => by
    unfold PairsAt pairs_; refine wb ?_; rw [ite_bind]
    refine ifd (and_congr_right fun _ => len_iff.symm) (bb (ask_iff fun v s1 => ?_)) (pairs_iff h l acc s)
    cases v with
    | none => exact (opt_none rfl).trans (pairs_iff h l acc s1)
    | some v =>
      refine (opt_some rfl).trans (bb (ask_iff fun t s2 => ?_))
      refine Iff.trans (iff_of_eq ?_) (pairs_iff h l (acc ++ [s!"{W.text x s}={t}"]) s2)
      congr 1; funext ts s3; rw [List.append_assoc]; rfl
theorem law : Law fns where
  cellGet W c s y := w1 (bf' gives_fail gives_pure)
  cellSet W c v s y := w1 (bf' gives_fail s1)
  cellCompare W a b c s y := contents_iff
  cellRich W a b c s y := w1 (if_iff gives_pure contents_iff)
  cellRepr W c s y := w1 (oi gives_pure fun _ => gives_pure)
  cellContents W c s y := w1 (oi gives_fail fun _ => gives_pure)
  cellPut W c v s y := s1
  revNew W t q s y := rev_iff
  revVector W t a n k s y := if_iff gives_fail (if_iff gives_fail rev_iff)
  revNext W r s y := by
    refine w1 (if_iff ?_ (sb gives_pure))
    cases e : (W.rev r s).seq with
    | none => exact (opt_none rfl).trans (pb (sb gives_throw))
    | some q =>
      refine (opt_some rfl).trans (bb (try_iff (fun e s1 => pb (sb (if_iff gives_pure gives_throw))) fun x s1 => pb (wb (sb gives_pure))))
  revLen W r s y := w1 (if_iff ml (size_iff fun n s => ml))
  revReduce W r s y := w1 (if_iff (io gives_fail fun q => md fun u s => md fun i s => ml) (md fun e s => md fun u s => ml))
  revSet W r x s y := ask_iff fun i s => w1 (if_iff (size_iff fun n s => wb (sb gives_pure)) gives_pure)
  nsNew W t s y := md fun x s => md fun d s => sb gives_pure
  nsInit W x a k s y := by
    refine w1 ?_
    rcases a with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, fun f => absurd f (by simp)⟩⟩ kw_iff
    · refine Iff.trans ⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g, fun f => absurd f (by simp)⟩⟩ ?_
      dsimp only; rw [ite_bind]
      exact bf (pb (put_iff fun s => kw_iff)) (ask_iff fun d s => put_iff fun s => kw_iff)
    · exact Iff.trans ⟨fun g => g.2.2 (by simp), fun g => ⟨nofun, nofun, fun _ => g⟩⟩ gives_fail
  nsRepr W x s y := by
    refine w1 (ask_iff fun i s1 => bf gives_pure (Iff.trans (exists_congr fun r => and_congr_left' ?_) finally_iff))
    have h := pairs_iff (W := W) (K := fun ts s' => r = (.ok s!"{if W.typeOf x s = W.nsType then "namespace" else W.tpName x s}({", ".intercalate ts})", s')) (y := r) (k := fun l => pure s!"{if W.typeOf x s = W.nsType then "namespace" else W.tpName x s}({", ".intercalate l})") (fun t s => gives_pure) (W.keys (W.dict x s1) s1) [] s1 (d := W.dict x s1)
    simp only [List.nil_append] at h; exact w1 h
  nsCompare W a b c s y := w1 (if_iff ask_last gives_pure)
  nsReduce W x s y := w1 (md fun e s => ml)
  nsReplace W x a k s y := w1 (if_iff gives_fail (ask_iff fun r s => w1 (if_iff gives_fail (ask_iff fun _ s => oi gives_pure fun k => wb (ask_iff fun _ s => gives_pure)))))
  nsMake W k s y := bb (md fun x s => bb (md fun d s => bb (sb (pb (oi gives_pure fun k => wb (ask_iff fun _ s => gives_pure))))))
end PyLean.CoreLibs.Sml
