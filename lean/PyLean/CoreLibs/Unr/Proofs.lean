import PyLean.CoreLibs.Unr.Laws

/-! Each of these functions of Python/errors.c gives what its law says. -/

namespace PyLean.CoreLibs.Unr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf')
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8)

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S}
theorem obj_iff {x : Option O} {N : Prop} {K : O → Prop} {p : P O S α} {q : O → P O S α} {y : R O S α} (h1 : N ↔ Gives p s y) (h2 : ∀ v, K v ↔ Gives (q v) s y) : Obj W x N K ↔ Gives (obj_ W x p q) s y := by
  unfold Obj obj_
  cases x with
  | none => exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ h1
  | some v =>
    by_cases e : v = W.none
    · dsimp only; rw [if_pos e]; subst e
      exact Iff.trans ⟨fun g => g.1 (.inr rfl), fun g => ⟨fun _ => g, fun _ a b => absurd (Option.some.inj a).symm b⟩⟩ h1
    · dsimp only; rw [if_neg e]
      exact Iff.trans ⟨fun g => g.2 v rfl e, fun g => ⟨fun a => absurd (by rcases a with a | a; cases a; exact Option.some.inj a) e, fun _ a _ => by cases a; exact g⟩⟩ (h2 v)
theorem wr_iff {f : Fx O S Unit} {k : P O S Bool} {K : St O S → Prop} {y : R O S Bool} (h : ∀ s, K s ↔ Gives k s y) : Wr y (f s) K ↔ Gives (wr_ f k) s y := call_iff (fun _ => ok) fun _ _ => h _
theorem clr_iff {k : P O S α} {K : St O S → Prop} {y : R O S α} (h : ∀ s, K s ↔ Gives k s y) : K (s.set none) ↔ Gives (clr_ k) s y := sb (h _)
theorem instead_iff {f : O} {g : Fx O S Unit} {t : String} {k : P O S Bool} {K : St O S → Prop} {y : R O S Bool} (h : ∀ s, K s ↔ Gives k s y) :
    Instead W y f (g s) t K ↔ Gives (call_ g >>= fun r => match r with | none => clr_ (wr_ (W.writeStr f t) k) | some _ => k) s y := call_iff (fun _ => sb (wr_iff h)) fun _ _ => h _
theorem crash_iff {y : R O S α} : Crash y s ↔ Gives crash s y := gives_fail
theorem end_iff {v : Option O} {f : O} {y : R O S Bool} : EndAt W y v f s ↔ Gives (end_ W v f) s y := by
  have fin {s : St O S} : (Wr y (W.writeStr f "\n" s) fun s => Wr y (W.flush f s) fun s => y = (.ok true, s)) ↔ Gives (wr_ (W.writeStr f "\n") (wr_ (W.flush f) (pure true))) s y := wr_iff fun _ => wr_iff fun _ => ok
  exact obj_iff fin fun v => wr_iff fun _ => instead_iff fun _ => fin
theorem name_iff {f : O} {g : Fx O S O} {K : St O S → Prop} {N : O → St O S → Prop} {k : P O S Bool} {q : O → P O S Bool} {y : R O S Bool} (h : ∀ s, K s ↔ Gives k s y) (h2 : ∀ m s, N m s ↔ Gives (q m) s y) : NameAt W y f (g s) K N ↔
    Gives (call_ g >>= fun r => match r with
      | none => clr_ (wr_ (W.writeStr f "<unknown>") k)
      | some m => withS fun s => if W.isStr m s = false then clr_ (wr_ (W.writeStr f "<unknown>") k) else q m) s y := by
  unfold NameAt
  refine call_iff (fun _ => sb (wr_iff h)) fun m s => ?_
  exact w1 (bf' (sb (wr_iff h)) (h2 _ _))
theorem qual_iff {t : O} {v : Option O} {f : O} {y : R O S Bool} : QualAt W y t v f s ↔ Gives (qual_ W t v f) s y :=
  w1 (bf' crash_iff (name_iff (fun _ => end_iff) fun _ _ => wr_iff fun _ => end_iff))
theorem class_iff {t : O} {v : Option O} {f : O} {y : R O S Bool} : ClassAt W y t v f s ↔ Gives (class_ W t v f) s y := by
  unfold ClassAt NameAt class_
  refine call_iff (fun s => ?_) fun m s => ?_
  · exact sb (wr_iff fun _ => qual_iff)
  refine w1 (bf' (sb (wr_iff fun _ => qual_iff)) ?_)
  exact if_iff qual_iff (wr_iff fun _ => wr_iff fun _ => qual_iff)
theorem byC_iff {t v b : Option O} {f : O} {y : R O S Bool} : ByC W y t v b f s ↔ Gives (byC_ W t v b f) s y := by
  have rest {s : St O S} : (Obj W t (y = (.ok false, s)) fun t => ClassAt W y t v f s) ↔ Gives (obj_ W t (pure false) fun t => class_ W t v f) s y := obj_iff ok fun _ => class_iff
  exact sb (obj_iff rest fun b => call_iff (fun _ => sb rest) fun _ _ => rest)
theorem print_iff {t v b : Option O} {f : O} {y : R O S Bool} : PrintAt W y t v b f s ↔ Gives (print_ W t v b f) s y := by
  unfold PrintAt print_
  refine call_iff (fun _ => byC_iff) fun g s => w1 (bf' byC_iff ?_)
  cases v with
  | none => exact (opt_none rfl).trans crash_iff
  | some x => exact (opt_some rfl).trans (call_iff (fun _ => byC_iff) fun _ _ => ok)
theorem file_iff {t v b msg obj : Option O} {f : O} {y : R O S Bool} : FileAt W y t v b msg obj f s ↔ Gives (file_ W t v b msg obj f) s y := by
  unfold FileAt file_
  refine obj_iff (obj_iff print_iff fun m => wr_iff fun _ => wr_iff fun _ => print_iff) fun o => ?_
  exact obj_iff (wr_iff fun _ => instead_iff fun _ => wr_iff fun _ => print_iff) fun m => wr_iff fun _ => wr_iff fun _ => instead_iff fun _ => wr_iff fun _ => print_iff
theorem exc_iff {t v b msg obj : Option O} {y : R O S Bool} : ExcAt W y t v b msg obj s ↔ Gives (exc_ W t v b msg obj) s y :=
  call_iff (fun _ => ok) fun _ _ => obj_iff ok fun _ => file_iff
theorem or_eq' {v : Option O} {a : O} (h : OrNone W v a) : a = v.getD W.none := by cases v with | none => exact h.1 rfl | some x => exact h.2 x rfl
theorem or_self {v : Option O} : OrNone W v (v.getD W.none) := by cases v with | none => exact ⟨fun _ => rfl, nofun⟩ | some x => exact ⟨nofun, fun _ h => by cases h; rfl⟩
theorem args_iff {t v b msg obj : Option O} {k : Option O → P O S α} {N : St O S → Prop} {K : O → St O S → Prop} {y : R O S α} (h1 : ∀ s, N s ↔ Gives (k none) s y) (h2 : ∀ a s, K a s ↔ Gives (k (some a)) s y) :
    ArgsAt W t v b msg obj s y N K ↔ Gives (makeArgs_ W t v b msg obj >>= k) s y := by
  unfold ArgsAt makeArgs_
  refine Iff.trans ⟨fun g => g _ _ _ _ _ or_self or_self or_self or_self or_self, fun g a b c d e ha hb hc hd he => by rw [or_eq' ha, or_eq' hb, or_eq' hc, or_eq' hd, or_eq' he]; exact g⟩ ?_
  refine bb (call_iff (fun _ => pb (h1 _)) fun a s => wb ?_)
  cases h : s.cur with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun n => absurd rfl n, fun _ => g⟩⟩ (pb (h2 _ _))
  | some e => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ (pb (h1 _))
theorem last_iff {t v b msg obj : Option O} {y : R O S Unit} : LastAt W y t v b msg obj s ↔ Gives (last_ W t v b msg obj) s y := beh (fun _ => exc_iff) fun _ _ => sb ok
theorem error_iff {m : String} {obj : Option O} {y : R O S Unit} : ErrorAt W y m obj s ↔ Gives (error_ W m obj) s y := by
  have go {msg : Option O} {s : St O S} : (FetchAt W.toWorld s fun t v b s => LastAt W y t v b msg obj s) ↔ Gives (fetch_ W.toWorld >>= fun r => last_ W r.1 r.2.1 r.2.2 msg obj) s y := fetch_iff fun _ _ _ _ => last_iff
  unfold ErrorAt error_
  refine call_iff (fun _ => go) fun m s => ?_
  exact go (msg := some m)
theorem hook_iff {t v b msg obj : Option O} {y : R O S Unit} : HookAt W y t v b msg obj s ↔ Gives (hook_ W t v b msg obj) s y := by
  unfold HookAt hook_
  refine args_iff (fun _ => error_iff) fun a s => call_iff (fun _ => error_iff) fun h s => ?_
  cases h with
  | none => exact (opt_none rfl).trans last_iff
  | some h => exact (opt_some rfl).trans (call_iff (fun _ => error_iff) fun _ _ => if_iff last_iff (call_iff (fun _ => error_iff) fun _ _ => sb ok))
theorem msg_iff {f : Option (List (Pc O))} {t v b obj : Option O} {y : R O S Unit} : MsgAt W y f t v b obj s ↔ Gives (text_ W f t v b obj) s y := by
  unfold MsgAt text_
  cases f with
  | none => exact (opt_none rfl).trans hook_iff
  | some f => exact (opt_some rfl).trans (call_iff (fun _ => sb hook_iff) fun _ _ => hook_iff)
theorem unr_iff {d : Nat} {f : Option (List (Pc O))} {obj : Option O} {y : R O S Unit} : UnrAt W y d f obj s ↔ Gives (unraisable_ W d f obj) s y := by
  unfold UnrAt unraisable_
  refine fetch_iff fun t v b s => if_iff last_iff ?_
  have go {b : Option O} {s : St O S} : (Behind (NormAll W.toWorld d t v b s) y fun r s => Obj W r.2.2 (MsgAt W y f r.1 r.2.1 r.2.2 obj s) fun b =>
      (W.isTb b s = false → MsgAt W y f r.1 r.2.1 (some b) obj s) ∧
      (W.isTb b s = true → Opt r.2.1 (Crash y s) fun v => Call (W.setTb v b s) (fun s => MsgAt W y f r.1 (some v) (some b) obj (s.set none)) fun _ s => MsgAt W y f r.1 (some v) (some b) obj s)) ↔
      Gives (normalize_ W.toWorld d t v b >>= fun r => obj_ W r.2.2 (text_ W f r.1 r.2.1 r.2.2 obj) fun b => withS fun s => if W.isTb b s = false then text_ W f r.1 r.2.1 (some b) obj else match r.2.1 with
        | none => crash
        | some v => call_ (W.setTb v b) >>= fun q => match q with | none => clr_ (text_ W f r.1 (some v) (some b) obj) | some _ => text_ W f r.1 (some v) (some b) obj) s y := by
    refine beh (fun r => Exs.law.normalize W.toWorld d t v b _ r) fun r s => obj_iff msg_iff fun b => w1 (bf' msg_iff ?_)
    obtain ⟨t, v, b'⟩ := r
    cases v with
    | none => exact (opt_none rfl).trans crash_iff
    | some v => exact (opt_some rfl).trans (call_iff (fun _ => sb msg_iff) fun _ _ => msg_iff)
  cases b with
  | some b => exact (opt_some rfl).trans go
  | none =>
    refine (opt_none rfl).trans (w1 ?_)
    cases h : W.frameTb s with
    | none => exact (opt_none rfl).trans go
    | some g => exact (opt_some rfl).trans (call_iff (fun _ => sb go) fun _ _ => go)
theorem law : Law fns where
  initTypes _ _ _ := call_iff (fun _ => ok) fun _ _ => ok
  makeArgs _ _ _ _ _ _ _ _ := last (args_iff (fun _ => ok) fun _ _ => ok)
  file _ _ _ _ _ _ _ _ _ := file_iff
  exc _ _ _ _ _ _ _ _ := exc_iff
  default W a s y := by
    refine w1 (bf' (beh (fun _ => setString_iff) fun _ _ => ok) ?_)
    generalize W.fields a s = p
    obtain ⟨t, v, b, msg, obj⟩ := p
    refine Iff.trans ⟨fun g => g _ _ _ _ _ rfl, fun g _ _ _ _ _ e => by cases e; exact g⟩ ?_
    exact beh (fun _ => exc_iff) fun _ _ => bf ok ok
  unraisable _ _ _ _ _ _ := unr_iff
  formatUnraisable _ _ _ _ _ := unr_iff
  formatObj _ _ _ _ _ _ := unr_iff
  writeUnraisable _ _ _ _ _ := unr_iff
end
end PyLean.CoreLibs.Unr
