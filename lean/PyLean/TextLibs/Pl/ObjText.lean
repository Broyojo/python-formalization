import PyLean.TextLibs.Pl.ObjRun

/-! The lazily set slots, `__str__`, `as_posix`, the normalized text, `==`, the order and the hash -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_)

section
variable {E : Env} {W : World PS Ob} {α : Type} {s : PS} {w : Bool} {i : Nat} {raw : List T}

theorem rawPath_run (h : Is E s w i raw) : Val E (rawPath (step E W) (.path w i)) s (.str (rawText w raw)) := by
  unfold rawPath; refine vb (s_raws h) fun s1 _ => ?_
  prim []
  match raw with
  | [] => exact val_pure _
  | [a] => exact val_pure _
  | a :: b :: l =>
    have : ¬(((a :: b :: l).length : Int) = 1) := by simp only [List.length_cons]; omega
    have e : (ofT (a :: b :: l)).isEmpty = false := rfl
    simp only [this, e]; prim [Bool.not_false]
    show Val E ((step E W).call "_.join(*_)" (.parser w :: .str a :: ofT (b :: l))) s1 _
    rw [s_joinA]; exact val_pure _
theorem a_raw (D : Deep E 1 W) (h : Is E s w i raw) : Val E (W.attr "_raw_path" (.path w i)) s (.str (rawText w raw)) := by
  obtain ⟨_, rfl, _, rfl⟩ := D; exact rawPath_run h
theorem c_parse (D : Deep E 1 W) (t : T) : W.call "_._parse_path(_)" [.path w i, .str t] = pure (.tup [.str (parse w t).1, .str (parse w t).2.1, .lst (ofT (parse w t).2.2)]) := by
  obtain ⟨_, rfl, _, rfl⟩ := D; exact parsePath_run _ ⟨i, rfl⟩ t
theorem c_format (D : Deep E 1 W) (d r : T) (l : List T) : W.call "_._format_parsed_parts(_, _, _)" [.path w i, .str d, .str r, .lst (ofT l)] = pure (.str (Text.format w (d, r, l))) := by
  obtain ⟨_, rfl, _, rfl⟩ := D; exact formatParts_run d r l
theorem Deep.one {k : Nat} (D : Deep E k W) : ∃ W', W = step E W' := by cases k with
  | zero => exact D
  | succ k => obtain ⟨W', e, _⟩ := D; exact ⟨W', e⟩

/-- A step whose state is known -/
theorem exb {β : Type} {m : PM α} {f : α → PM β} {a : α} {s1 : PS} {R : β → PS → Prop} (e : m s = (.ok a, s1)) (l : Le E s s1) (k : To E (f a) s1 R) : To E (m >>= f) s R := by
  obtain ⟨b, s2, e', l', r⟩ := k; exact ⟨b, s2, by rw [bind_run, e]; exact e', l.trans l', r⟩
theorem set_drv (h : Is E s w i raw) : ∃ s', (step E W).setattr "_drv" (.path w i) (.str (pts w raw).1) s = (.ok (), s') ∧ Le E s s' ∧ ∃ r, s.heap[i]? = some r ∧ s'.heap[i]? = some { r with drv := some (pts w raw).1 } :=
  set_slot (f := fun r => { r with drv := some (pts w raw).1 }) h fun r f => { f with drv := fun _ e => (Option.some.inj e).symm }
theorem set_root (h : Is E s w i raw) : ∃ s', (step E W).setattr "_root" (.path w i) (.str (pts w raw).2.1) s = (.ok (), s') ∧ Le E s s' ∧ ∃ r, s.heap[i]? = some r ∧ s'.heap[i]? = some { r with root := some (pts w raw).2.1 } :=
  set_slot (f := fun r => { r with root := some (pts w raw).2.1 }) h fun r f => { f with root := fun _ e => (Option.some.inj e).symm }
theorem set_tail (h : Is E s w i raw) {v : Ob} (hv : namesOf s v = (pts w raw).2.2) :
    ∃ s', (step E W).setattr "_tail_cached" (.path w i) v s = (.ok (), s') ∧ Le E s s' ∧ ∃ r, s.heap[i]? = some r ∧ s'.heap[i]? = some { r with tail := some (pts w raw).2.2 } := by
  have := set_slot (f := fun r => { r with tail := some (pts w raw).2.2 }) h fun r f => { f with tail := fun _ e => (Option.some.inj e).symm }
  rw [← hv] at this ⊢; exact this
/-- `drive`, `root` and `_tail`: the slot, which is set from the parsed text if it is not there -/
theorem parsed_run {n : String} {f : α → Ob} {g : Rec → Option α} {v : α} (D : Deep E 1 W) (h : Is E s w i raw)
    (hn : ∀ W, (step E W).attr n (.path w i) = (do let r ← rec_ i; slot n f (g r))) (hg : ∀ r, Fits E w raw r → HasOr (g r) v)
    (hv : ∀ r : Rec, r.drv = some (pts w raw).1 → r.root = some (pts w raw).2.1 → r.tail = some (pts w raw).2.2 → g r = some v) : Val E (parsed W n (.path w i)) s (f v) := by
  obtain ⟨W', rfl⟩ := D.one
  have hn := hn W'
  unfold parsed; rcases slot_or (n := n) (f := f) h hg with k | k
  · rw [hn]; exact k.try_
  · rw [hn]; refine Er.try_ ⟨s, k, .refl _⟩ rfl fun s0 l0 => ?_
    refine vb (a_raw D (h.le l0)) fun s1 l1 => ?_
    rw [c_parse D, pb]; rw [s_triple, pb]
    have h1 := (h.le l0).le l1
    obtain ⟨s2, e2, l2, r1, _, a2⟩ := set_drv (W := W') h1
    refine exb e2 l2 ?_
    obtain ⟨s3, e3, l3, r2, b3, a3⟩ := set_root (W := W') (h1.le l2)
    refine exb e3 l3 ?_
    obtain ⟨s4, e4, l4, r3, b4, a4⟩ := set_tail (W := W') (v := .lst (ofT (pts w raw).2.2)) ((h1.le l2).le l3) (strs_ofT _)
    refine exb e4 l4 ?_
    rw [a2] at b3; cases b3; rw [a3] at b4; cases b4
    obtain ⟨r, e5, hf, h5⟩ := (((h1.le l2).le l3).le l4).run
    rw [a4] at h5; cases h5
    refine ⟨f v, s4, ?_, .refl _, rfl⟩
    rw [bind_run, e5]; dsimp only; rw [hv _ rfl rfl rfl]; rfl
theorem a_drive (D : Deep E 2 W) (h : Is E s w i raw) : Val E (W.attr "drive" (.path w i)) s (.str (pts w raw).1) := by
  obtain ⟨_, rfl, D⟩ := D; exact parsed_run (n := "_drv") (f := Ob.str) (g := Rec.drv) D h (fun _ => rfl) (fun _ f => f.drv) fun _ a _ _ => a
theorem a_root (D : Deep E 2 W) (h : Is E s w i raw) : Val E (W.attr "root" (.path w i)) s (.str (pts w raw).2.1) := by
  obtain ⟨_, rfl, D⟩ := D; exact parsed_run (n := "_root") (f := Ob.str) (g := Rec.root) D h (fun _ => rfl) (fun _ f => f.root) fun _ _ a _ => a
theorem a_tail (D : Deep E 2 W) (h : Is E s w i raw) : Val E (W.attr "_tail" (.path w i)) s (.lst (ofT (pts w raw).2.2)) := by
  obtain ⟨_, rfl, D⟩ := D; exact parsed_run (n := "_tail_cached") (f := fun l => Ob.lst (ofT l)) (g := Rec.tail) D h (fun _ => rfl) (fun _ f => f.tail) fun _ _ _ a => a

/-- `try: return self.n; except AttributeError: self.n = make(); return self.n` -/
theorem cached_run {n : String} {f : α → Ob} {g : Rec → Option α} {u : α → Rec → Rec} {v : α} {mk : PM Ob} (h : Is E s w i raw)
    (hn : (step E W).attr n (.path w i) = (do let r ← rec_ i; slot n f (g r))) (hs : ∀ s, (step E W).setattr n (.path w i) (f v) s = setRec i (u v) s)
    (hg : ∀ r, Fits E w raw r → HasOr (g r) v) (hu : ∀ r, Fits E w raw r → Fits E w raw (u v r)) (hv : ∀ r, g (u v r) = some v) (hm : ∀ s', Le E s s' → Val E mk s' (f v)) : Val E (cached (step E W) n mk (.path w i)) s (f v) := by
  unfold cached; rcases slot_or (n := n) (f := f) h hg with k | k
  · rw [hn]; exact k.try_
  · rw [hn]; refine Er.try_ ⟨s, k, .refl _⟩ rfl fun s0 l0 => ?_
    refine vb (hm s0 l0) fun s1 l1 => ?_
    obtain ⟨s2, e2, l2, r1, _, a2⟩ := set_slot ((h.le l0).le l1) hu
    refine exb ((hs s1).trans e2) l2 ?_
    obtain ⟨r, e5, hf, h5⟩ := (((h.le l0).le l1).le l2).run
    rw [a2] at h5; cases h5
    refine ⟨f v, s2, ?_, .refl _, rfl⟩
    rw [bind_run, e5]; dsimp only; rw [hv]; rfl
/-- `__str__` is `Text.show_`. -/
theorem pureStr_run (D : Deep E 2 W) (h : Is E s w i raw) : Val E (pureStr W (.path w i)) s (.str (show_ w (pts w raw))) := by
  obtain ⟨W', rfl⟩ := D.one
  refine cached_run (n := "_str") (f := Ob.str) (g := Rec.str) (u := fun v r => { r with str := some v }) h rfl (fun _ => rfl) (fun _ f => f.str) (fun _ f => { f with str := fun _ e => (Option.some.inj e).symm }) (fun _ => rfl) fun s1 l1 => ?_
  have h := h.le l1
  refine vb (a_drive D h) fun s2 l2 => ?_
  have h := h.le l2
  refine vb (a_root D h) fun s3 l3 => ?_
  have h := h.le l3
  refine vb (a_tail D h) fun s4 l4 => ?_
  rw [c_format D.less, pb]; prim []
  unfold show_; dsimp only
  show Val E (if (!(Text.format w (pts w raw)).isEmpty) = true then pure (Ob.str (Text.format w (pts w raw))) else pure (Ob.str (cs "."))) s4 _
  by_cases k : (Text.format w (pts w raw)).isEmpty = true
  · rw [k]; exact val_pure _
  · rw [Bool.eq_false_iff.2 k]; exact val_pure _
theorem c_str (D : Deep E 3 W) (h : Is E s w i raw) : Val E (W.call "str(_)" [.path w i]) s (.str (show_ w (pts w raw))) := by
  obtain ⟨_, rfl, D⟩ := D; exact pureStr_run D h
theorem asPosix_run (D : Deep E 3 W) (h : Is E s w i raw) : Val E (asPosix W (.path w i)) s (.str ((show_ w (pts w raw)).map fun c => if c == sepOf w then 47 else c)) := by
  unfold asPosix; refine vb (c_str D h) fun s1 _ => ?_
  obtain ⟨W', rfl⟩ := D.one; prim []; exact val_pure _
theorem c_posix (D : Deep E 4 W) (h : Is E s w i raw) : Val E (W.call "_.as_posix()" [.path w i]) s (.str ((show_ w (pts w raw)).map fun c => if c == sepOf w then 47 else c)) := by
  obtain ⟨_, rfl, D⟩ := D; exact asPosix_run D h
/-- `_str_normcase`: the text, through `str.lower` on Windows -/
theorem strNormcase_run (D : Deep E 3 W) (h : Is E s w i raw) : Val E (strNormcase W (.path w i)) s (.str (norm E w (pts w raw))) := by
  obtain ⟨W', rfl⟩ := D.one
  refine cached_run (n := "_str_normcase_cached") (f := Ob.str) (g := Rec.norm) (u := fun v r => { r with norm := some v }) h rfl (fun _ => rfl) (fun _ f => f.norm) (fun _ f => { f with norm := fun _ e => (Option.some.inj e).symm }) (fun _ => rfl)
    fun s1 l1 => ?_
  prim []; cases w
  · exact c_str D (h.le l1)
  · refine vb (c_str D (h.le l1)) fun s2 _ => ?_
    prim []; exact val_pure _
theorem a_norm (D : Deep E 4 W) (h : Is E s w i raw) : Val E (W.attr "_str_normcase" (.path w i)) s (.str (norm E w (pts w raw))) := by
  obtain ⟨_, rfl, D⟩ := D; exact strNormcase_run D h
/-- `hash(p)` is the hash of that text. -/
theorem pureHash_run (D : Deep E 4 W) (h : Is E s w i raw) : Val E (pureHash W (.path w i)) s (.int (E.hash (norm E w (pts w raw)))) := by
  obtain ⟨W', rfl⟩ := D.one
  refine cached_run (n := "_hash") (f := Ob.int) (g := Rec.hash) (u := fun v r => { r with hash := some v }) h rfl (fun _ => rfl) (fun _ f => f.hash) (fun _ f => { f with hash := fun _ e => (Option.some.inj e).symm }) (fun _ => rfl)
    fun s1 l1 => ?_
  refine vb (a_norm D (h.le l1)) fun s2 _ => ?_
  prim []; exact val_pure _
theorem partsNormcase_run (D : Deep E 4 W) (h : Is E s w i raw) : Val E (partsNormcase W (.path w i)) s (.lst (ofT (cut (sepOf w) (norm E w (pts w raw))))) := by
  obtain ⟨W', rfl⟩ := D.one
  refine cached_run (n := "_parts_normcase_cached") (f := fun l => Ob.lst (ofT l)) (g := Rec.parts) (u := fun v r => { r with parts := some v }) h rfl
    (fun s => by show setRec i (fun r => { r with parts := some (strs (ofT _)) }) s = _; rw [strs_ofT]) (fun _ f => f.parts) (fun _ f => { f with parts := fun _ e => (Option.some.inj e).symm }) (fun _ => rfl) fun s1 l1 => ?_
  refine vb (a_norm D (h.le l1)) fun s2 _ => ?_
  prim []; exact val_pure _
theorem a_pnorm (D : Deep E 5 W) (h : Is E s w i raw) : Val E (W.attr "_parts_normcase" (.path w i)) s (.lst (ofT (cut (sepOf w) (norm E w (pts w raw))))) := by
  obtain ⟨_, rfl, D⟩ := D; exact partsNormcase_run D h
/-- `p == q`: the same flavour and the same normalized text -/
theorem pureEq_run {w' : Bool} {j : Nat} {raw' : List T} (D : Deep E 4 W) (h : Is E s w i raw) (h' : Is E s w' j raw') :
    Val E (pureEq W (.path w i, .path w' j)) s (.bool (norm E w (pts w raw) == norm E w' (pts w' raw') && w == w')) := by
  obtain ⟨W', rfl⟩ := D.one
  unfold pureEq; prim []
  refine vb (a_norm D h) fun s1 l1 => vb (a_norm D (h'.le l1)) fun s2 l2 => ?_
  prim []
  by_cases k : (norm E w (pts w raw) == norm E w' (pts w' raw')) = true
  · rw [k]; exact val_pure _
  · rw [Bool.eq_false_iff.2 k]; exact val_pure _
theorem pureEq_other (D : Deep E 0 W) (t : T) : pureEq W (.path w i, .str t) = pure .nimpl := by obtain ⟨W', rfl⟩ := D; rfl
/-- The value of `<`, `<=`, `>` and `>=` for two paths of one flavour: that of the lists `_parts_normcase` -/
def cmpOf (n : String) (a b : List T) : Bool := match n with
  | "_ < _" => decide (a < b)
  | "_ <= _" => decide (a ≤ b)
  | "_ > _" => decide (b < a)
  | _ => decide (b ≤ a)
def Cmp (n : String) : Prop := n = "_ < _" ∨ n = "_ <= _" ∨ n = "_ > _" ∨ n = "_ >= _"
theorem order_run {n : String} (hn : Cmp n) {j : Nat} {raw' : List T} (D : Deep E 5 W) (h : Is E s w i raw) (h' : Is E s w j raw') :
    Val E (order W n (.path w i, .path w j)) s (.bool (cmpOf n (cut (sepOf w) (norm E w (pts w raw))) (cut (sepOf w) (norm E w (pts w raw'))))) := by
  obtain ⟨W', rfl⟩ := D.one
  unfold order; prim [beq_self_eq_true]
  refine vb (a_pnorm D h) fun s1 l1 => vb (a_pnorm D (h'.le l1)) fun s2 l2 => ?_
  rcases hn with rfl | rfl | rfl | rfl <;> prim [] <;> exact val_pure _
/-- Between the flavours there is no order. -/
theorem order_mixed {n : String} {j : Nat} (D : Deep E 0 W) : order W n (.path w i, .path (!w) j) = pure .nimpl := by
  obtain ⟨W', rfl⟩ := D; unfold order; prim []; cases w <;> rfl
end
end PyLean.TextLibs.Pl.Obj
