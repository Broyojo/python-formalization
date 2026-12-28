import PyLean.TextLibs.Rt.MdSet

/-! `Maildir.__setitem__` (Lib/mailbox.py:353-378) on a mailbox that was just opened: its table is empty until the first lookup reads the directories -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Mda

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Mb PyLean.TextLibs.Mb.Md PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T M)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok)
open PyLean.Binary64 (F64)

/-- `rescan_run`, with the origin of the time that is noted -/
theorem rescan_now {U F : Type} {W : MdW U F} {V : U → View} (H : Reads W V) {s : Mdir} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) (u : U) : ∃ t u', rescan W (s, u) = (.ok (), { s with toc := table (V u) s, read := t }, u') ∧ V u' = V u ∧ ∃ v v', W.now v = (.ok t, v') := by
  unfold rescan; rw [bind_of (set_run _ _)]
  obtain ⟨u1, h1, v1⟩ := H.list s.cur u
  obtain ⟨u2, h2, v2⟩ := scan1_run H (cs "cur") s.cur ((V u).list s.cur) { s with toc := [] } u1
  have a : scanDir W true ({ s with toc := [] }, u) = scan1 W (cs "cur") s.cur ((V u).list s.cur) ({ s with toc := [] }, u1) := by unfold scanDir; rw [bind_of (self_run _)]; exact bind_of (low_of h1)
  rw [bind_of (a.trans h2)]
  obtain ⟨u3, h3, v3⟩ := H.list s.new u2
  obtain ⟨u4, h4, v4⟩ := scan1_run H (cs "new") s.new ((V u2).list s.new) { s with toc := (((V u).list s.cur).filter fun e => e.head? ≠ some 46 ∧ (V u1).isdir (pj s.cur e) = false).map (fun e => (stem s.colon e, pj (cs "cur") e)) |>.foldl (fun d p => put d p.1 p.2) [] } u3
  have b : ∀ d, scanDir W false ({ s with toc := d }, u2) = scan1 W (cs "new") s.new ((V u2).list s.new) ({ s with toc := d }, u3) := by intro d; unfold scanDir; rw [bind_of (self_run _)]; exact bind_of (low_of h3)
  rw [bind_of ((b _).trans h4)]
  obtain ⟨t, u5, h5, v5⟩ := H.now u4
  rw [bind_of (low_of h5)]
  refine ⟨t, u5, ?_, by rw [v5, v4, v3, v2, v1], u4, u5, h5⟩
  rw [set_run]; unfold Md.table places names; rw [List.foldl_append, v3, v2, v1, ← hc, ← hn]
/-- The mailbox as `Maildir(path)` leaves it: the table is empty. No name has a slash. -/
structure Opened (C : Look) (s : Mdir) (u : Dk) : Prop where
  path : s.path ≠ []
  colon : s.colon = 58
  cur : s.cur = pj s.path (cs "cur")
  new : s.new = pj s.path (cs "new")
  toc : s.toc = []
  slash : ∀ e ∈ C.names, 47 ∉ e
  dirs : u s.cur = none ∧ u s.new = none
/-- A time is not later than itself by more than two seconds and the skew: so for every finite time and a skew that is not below -2. -/
def Near (E : Env) (s : Mdir) : Prop := F64.gt (F64.sub E.now E.now) (F64.add (fl 2) s.skew) = false
/-- `SetLaw` for a mailbox that was just opened. `Seen` says here that cur or new has a later time than 0, which the new object has noted, or that the clock is at most 2.1 seconds after 0. -/
def SetOpenLaw (f : SetFn) : Prop := ∀ (E : Env) (C : Look) (W : MdW Dk T) (n : Nat) (key : T) (m : MIn) (b : B) (d : String) (i : T) (t : F64) (s : Mdir) (u : Dk), Msg E m b d i t → Opened C s u → Seen E C s → Near E s →
  let r := f (dW E (lW C W)) n key m (s, u)
  (place (vw C u) s key = none → r.1 = .error (missing key) ∧ r.2.2 = u) ∧
  ∀ (d0 : String) (e0 : T), d0 = "new" ∨ d0 = "cur" → 47 ∉ e0 → place (vw C u) s key = some (cs d0 ++ 47 :: e0) →
    Unused C s u (keyOf E s.count) → named (keyOf E s.count) i ∈ C.names →
    r.1 = .ok () ∧ r.2.2 = upd (upd u (inDir s.path d0 e0) none) (if m.md.isSome = true then inDir s.path d (key ++ tag (named [] i)) else inDir s.path d0 (key ++ tag e0)) (some ⟨b, E.now, t⟩)
def SetOpen : Prop := SetOpenLaw fun W n k m => Md.setitem W n k m

theorem rescan_at (E : Env) (C : Look) (W : MdW Dk T) {s : Mdir} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) (u : Dk) :
    rescan (dW E (lW C W)) (s, u) = (.ok (), { s with toc := Md.table (vw C u) s, read := E.now }, u) := by
  obtain ⟨t, u', e, h, v, v', g⟩ := rescan_now (reads E C W) hc hn u
  have g : ((.ok E.now, v) : Py F64 × Dk) = (.ok t, v') := g
  injection g with g1 _; injection g1 with g1
  rw [vw_inj h, ← g1] at e; exact e
theorem refresh_seen {E : Env} {C : Look} {W : MdW Dk T} {s : Mdir} {u : Dk} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) (hd : u s.cur = none ∧ u s.new = none) (hs : Seen E C s) :
    ∃ a b, refresh (dW E (lW C W)) (s, u) = (.ok (), { s with toc := Md.table (vw C u) s, mcur := a, mnew := b, read := E.now }, u) := by
  unfold refresh
  rw [bind_of (low_of (show (dW E (lW C W)).now u = (.ok E.now, u) from rfl)), bind_of (self_run _), ite_run]
  split
  · rename_i g
    have m : ∀ p, u p = none → (dW E (lW C W)).mtime p u = (.ok (C.mt p), u) := fun p h => by
      show ((.ok (match u p with | some x => x.mtime | none => C.mt p), u) : Py F64 × Dk) = _; rw [h]
    have a : newer (dW E (lW C W)) true (s, u) = (.ok (F64.gt (C.mt s.cur) s.mcur), { s with mcur := C.mt s.cur }, u) := by
      unfold newer; rw [bind_of (self_run _)]; simp only [ite_true]; rw [bind_of (low_of (m _ hd.1)), bind_of (set_run _ _), ret_run]
    have b : newer (dW E (lW C W)) false ({ s with mcur := C.mt s.cur }, u) = (.ok (F64.gt (C.mt s.new) s.mnew), { s with mcur := C.mt s.cur, mnew := C.mt s.new }, u) := by
      unfold newer; rw [bind_of (self_run _)]; simp only [Bool.false_eq_true, ite_false]; rw [bind_of (low_of (m _ hd.2)), bind_of (set_run _ _), ret_run]
    rw [bind_of a, bind_of b, ite_run, if_neg]
    · exact ⟨_, _, rescan_at E C W (s := { s with mcur := C.mt s.cur, mnew := C.mt s.new }) hc hn u⟩
    · rintro ⟨h1, h2⟩
      rcases hs with h | h | h
      · rw [g] at h; cases h
      · rw [h1] at h; cases h
      · rw [h2] at h; cases h
  · exact ⟨s.mcur, s.mnew, rescan_at E C W hc hn u⟩
/-- The first lookup gives the place of the key, and leaves a table that is up to date. -/
theorem lookup_open {E : Env} {C : Look} {W : MdW Dk T} {s : Mdir} {u : Dk} (R : Opened C s u) (hs : Seen E C s) (k : T) :
    ∃ a b, Md.lookup (dW E (lW C W)) k (s, u) = ((match place (vw C u) s k with | some p => .ok p | none => .error (missing k)), { s with toc := Md.table (vw C u) s, mcur := a, mnew := b, read := E.now }, u) := by
  obtain ⟨a, b, e⟩ := refresh_seen (W := W) R.cur R.new R.dirs hs
  refine ⟨a, b, ?_⟩
  unfold Md.lookup; rw [bind_of (self_run _)]; dsimp only
  rw [show getD_ s.toc k = none by rw [R.toc]; rfl]; dsimp only
  rw [bind_of (ret_run _ _)]; dsimp only
  rw [bind_of e, bind_of (self_run _)]; dsimp only
  rw [table_get]
  cases place (vw C u) s k <;> rfl
theorem setOpen_proven : SetOpen := by
  intro E C W n key m b d i t s u hm R hseen hnear
  obtain ⟨x, y, e⟩ := lookup_open (W := W) R hseen key
  generalize hs' : ({ s with toc := Md.table (vw C u) s, mcur := x, mnew := y, read := E.now } : Mdir) = s' at e
  have R' : Ready C s' u := by subst hs'; exact ⟨R.path, R.colon, R.cur, R.new, rfl, R.slash, R.dirs⟩
  have pl : place (vw C u) s' key = place (vw C u) s key := by subst hs'; rfl
  constructor
  · intro h
    rw [h] at e; dsimp only at e
    show (Md.setitem (dW E (lW C W)) n key m (s, u)).1 = _ ∧ (Md.setitem (dW E (lW C W)) n key m (s, u)).2.2 = u
    unfold Md.setitem; rw [bind_run, e]; exact ⟨rfl, rfl⟩
  · intro d0 e0 h0 hs hp hu hin
    obtain ⟨u1, l1, v1⟩ := lookup_run (reads E C W) (real_ R' u) R'.toc (pl.trans hp)
    rw [vw_inj v1] at l1
    rw [hp] at e; dsimp only at e
    have same : Md.setitem (dW E (lW C W)) n key m (s, u) = Md.setitem (dW E (lW C W)) n key m (s', u) := by
      unfold Md.setitem; rw [bind_of e, bind_of l1]
    have q := (setReal_proven E C W n key m b d i t s' u hm R').2 d0 e0 h0 hs (pl.trans hp) (by subst hs'; exact hu) (by subst hs'; exact hin) (.inl (by subst hs'; exact hnear))
    show (Md.setitem (dW E (lW C W)) n key m (s, u)).1 = _ ∧ (Md.setitem (dW E (lW C W)) n key m (s, u)).2.2 = _
    rw [same]
    have p : s'.path = s.path := by subst hs'; rfl
    rw [← p]; exact q

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
theorem opened1 : Opened c1 s0 (fulls [oldP]) := ⟨by decide, rfl, by decide +kernel, by decide +kernel, rfl, by decide, by decide +kernel⟩
theorem open_at {f : SetFn} (h : SetOpenLaw f) {m : MIn} {b : B} {d : String} {i : T} {t : F64} (hm : Msg e0 m b d i t) (hi : named (keyOf e0 1) i ∈ c1.names) :
    seeS (f (dW e0 (lW c1 wZ)) 9 (cs "a") m (s0, fulls [oldP])) = seeS (Md.setitem (dW e0 (lW c1 wZ)) 9 (cs "a") m (s0, fulls [oldP])) := by
  have hp : place (vw c1 (fulls [oldP])) s0 (cs "a") = some (cs "new" ++ 47 :: cs "a:2,S") := by decide +kernel
  have se : Seen e0 c1 s0 := .inr (.inl (by decide +kernel))
  have ne : Near e0 s0 := by unfold Near; decide +kernel
  obtain ⟨a1, a2⟩ := (h e0 c1 wZ 9 (cs "a") m b d i t s0 _ hm opened1 se ne).2 "new" (cs "a:2,S") (.inl rfl) (by decide) hp unused1 hi
  obtain ⟨b1, b2⟩ := (setOpen_proven e0 c1 wZ 9 (cs "a") m b d i t s0 _ hm opened1 se ne).2 "new" (cs "a:2,S") (.inl rfl) (by decide) hp unused1 hi
  unfold seeS; dsimp only at a1 a2 b1 b2
  rw [a1, a2, b1, b2]
/-- Looking only into the table that is there; adding the message first and passing over a key that the table does not have; keeping the old file -/
theorem open_wrong :
    ¬SetOpenLaw (fun W n k m => do if (getD_ (← self_).toc k).isSome = true then Md.setitem W n k m else raise (missing k)) ∧
    ¬SetOpenLaw (fun W n k m => do if (getD_ (← self_).toc k).isSome = true then Md.setitem W n k m else do let _ ← Md.add W n m; return ()) ∧
    ¬SetOpenLaw (fun W n k m => Md.setitem { W with remove := fun p => if (cs "p/tmp").isPrefixOf p = true then W.remove p else pure () } n k m) :=
  have b := Msg.bytes (E := e0) [97, 10]
  have i1 : named (keyOf e0 1) [] ∈ c1.names := by decide +kernel
  have m := Msg.maildir (E := e0) ⟨0, none, none, none⟩ "cur" (cs "2,F") (fl 9) (.inr rfl)
  have i2 : named (keyOf e0 1) (cs "2,F") ∈ c1.names := by decide +kernel
  ⟨fun h => no (open_at h (m := mB) b i1), fun h => no (open_at h (m := mB) b i1), fun h => no (open_at h (m := mF) m i2)⟩
end PyLean.TextLibs.Rt.Mda
