import PyLean.TextLibs.Dom.ExpatDoc

/-!
The field internalSubset of a node, set early or late: no callback of the builder reads it (without a filter), so the result is the same.
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- The heap with another internal subset for the node d -/
def sig (d : Nat) (t : Option T) (h : H) : H := h.upd d fun x => { x with sub := t }
def sigB (d : Nat) (t : Option T) (s : B) : B := { s with h := sig d t s.h }
def sigS (d : Nat) (t : Option T) (r : S) : S := (r.1, sigB d t r.2)
def sigR {α} (d : Nat) (t : Option T) (r : R α) : R α := (r.1, sig d t r.2)

theorem sig_top (d t h) : (sig d t h).top = h.top := rfl
theorem sig_nd (d t h j) : (sig d t h).nd j = if j = d then { h.nd j with sub := t } else h.nd j := rfl
section
variable (d : Nat) (t : Option T) (h : H) (j : Nat)
theorem sig_ty : ((sig d t h).nd j).ty = (h.nd j).ty := by rw [sig_nd]; split <;> rfl
theorem sig_name : ((sig d t h).nd j).name = (h.nd j).name := by rw [sig_nd]; split <;> rfl
theorem sig_data : ((sig d t h).nd j).data = (h.nd j).data := by rw [sig_nd]; split <;> rfl
theorem sig_ns : ((sig d t h).nd j).ns = (h.nd j).ns := by rw [sig_nd]; split <;> rfl
theorem sig_pre : ((sig d t h).nd j).pre = (h.nd j).pre := by rw [sig_nd]; split <;> rfl
theorem sig_loc : ((sig d t h).nd j).loc = (h.nd j).loc := by rw [sig_nd]; split <;> rfl
theorem sig_parent : ((sig d t h).nd j).parent = (h.nd j).parent := by rw [sig_nd]; split <;> rfl
theorem sig_prev : ((sig d t h).nd j).prev = (h.nd j).prev := by rw [sig_nd]; split <;> rfl
theorem sig_next : ((sig d t h).nd j).next = (h.nd j).next := by rw [sig_nd]; split <;> rfl
theorem sig_doc : ((sig d t h).nd j).doc = (h.nd j).doc := by rw [sig_nd]; split <;> rfl
theorem sig_kids : ((sig d t h).nd j).kids = (h.nd j).kids := by rw [sig_nd]; split <;> rfl
theorem sig_attrs : ((sig d t h).nd j).attrs = (h.nd j).attrs := by rw [sig_nd]; split <;> rfl
theorem sig_attrsNS : ((sig d t h).nd j).attrsNS = (h.nd j).attrsNS := by rw [sig_nd]; split <;> rfl
theorem sig_owner : ((sig d t h).nd j).owner = (h.nd j).owner := by rw [sig_nd]; split <;> rfl
theorem sig_doctype : ((sig d t h).nd j).doctype = (h.nd j).doctype := by rw [sig_nd]; split <;> rfl
theorem sig_noName : ((sig d t h).nd j).noName = (h.nd j).noName := by rw [sig_nd]; split <;> rfl
end
theorem sig_upd {d t h} (n : Nat) (f : Nd → Nd) (hf : ∀ y v, f { y with sub := v } = { f y with sub := v }) : (sig d t h).upd n f = sig d t (h.upd n f) := by
  unfold sig H.upd; congr 1; funext j; dsimp only
  by_cases a : j = n <;> by_cases b : j = d
  · rw [if_pos a, if_pos b, if_pos b, if_pos a]; exact hf _ _
  · rw [if_pos a, if_neg b, if_neg b, if_pos a]
  · rw [if_neg a, if_pos b, if_pos b, if_neg a]
  · rw [if_neg a, if_neg b, if_neg b, if_neg a]
theorem sig_alloc {d t} {h : H} (x : Nd) (hd : d < h.top) : alloc x (sig d t h) = ((alloc x h).1, sig d t (alloc x h).2) := by
  unfold alloc sig H.upd; refine Prod.ext rfl ?_; dsimp only; congr 1; funext j
  by_cases a : j = h.top
  · rw [if_pos a, if_neg (by omega), if_pos a]
  · by_cases b : j = d
    · rw [if_neg a, if_pos b, if_pos b, if_neg a]
    · rw [if_neg a, if_neg b, if_neg b, if_neg a]

/-! ### The heap -/
syntax "sig_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sig_simp) => `(tactic| sig_simp [])
  | `(tactic| sig_simp [$ls,*]) => `(tactic| simp (disch := (first | assumption | (intros; rfl) | (simp only [upd_top, sig_top, alloc]; omega))) only [sig_ty, sig_name, sig_data, sig_ns, sig_pre, sig_loc, sig_parent, sig_prev, sig_next, sig_doc, sig_kids, sig_attrs, sig_attrsNS, sig_owner, sig_doctype, sig_noName, sig_top, sig_upd, sig_alloc,
      H.sParent, H.sPrev, H.sNext, H.sKids, H.sClear, H.sData, sAttrs, sAttrsNS, $ls,*])
variable {d : Nat} {t : Option T}
theorem sig_clearId (n : Nat) (h : H) : clearId n (sig d t h) = sig d t (clearId n h) := by
  unfold clearId; sig_simp; split
  · rfl
  · split <;> rfl
theorem sig_clearIf (b : Bool) (n : Nat) (h : H) : clearIf b n (sig d t h) = sig d t (clearIf b n h) := by unfold clearIf; split; exact sig_clearId _ _; rfl
theorem sig_docElem (h : H) (p : Nat) : docElem (sig d t h) p = docElem h p := by unfold docElem; sig_simp
theorem sig_append (p c : Nat) (h : H) : appendRaw p c (sig d t h) = sig d t (appendRaw p c h) := by
  unfold appendRaw; sig_simp; cases (h.nd p).kids.getLast? <;> sig_simp
theorem sig_oPrev (a v : Option Nat) (h : H) : (sig d t h).oPrev a v = sig d t (h.oPrev a v) := by cases a <;> unfold H.oPrev <;> sig_simp
theorem sig_oNext (a v : Option Nat) (h : H) : (sig d t h).oNext a v = sig d t (h.oNext a v) := by cases a <;> unfold H.oNext <;> sig_simp
theorem sig_noKids (h : H) (p : Nat) (a b : String) : noKids (sig d t h) p a b = noKids h p a b := by unfold noKids; sig_simp
theorem sig_docRemove (p c : Nat) (h : H) : docRemove p c (sig d t h) = sigR d t (docRemove p c h) := by
  unfold docRemove; dsimp only; rw [sig_kids]
  have key : ((((sig d t h).sKids p ((h.nd p).kids.erase c)).sNext c none).sPrev c none).sParent c none = sig d t ((((h.sKids p ((h.nd p).kids.erase c)).sNext c none).sPrev c none).sParent c none) := by sig_simp
  split
  · rfl
  · rw [key, sig_docElem]; split <;> rfl
theorem sig_nodeRemove (p c : Nat) (h : H) : nodeRemove p c (sig d t h) = sigR d t (nodeRemove p c h) := by
  unfold nodeRemove; sig_simp [sig_oPrev, sig_oNext, sig_clearIf]; split <;> rfl
theorem sig_remove (p c : Nat) (h : H) : removeChild p c (sig d t h) = sigR d t (removeChild p c h) := by
  unfold removeChild; rw [sig_docRemove, sig_nodeRemove, sig_noKids, sig_ty]
  repeat' split
  all_goals rfl
theorem sig_clearOwner (a : Nat) (h : H) : clearOwner a (sig d t h) = sig d t (clearOwner a h) := by
  unfold clearOwner; sig_simp; cases (h.nd a).owner <;> dsimp only; exact sig_clearId _ _
theorem sig_setValue (a : Nat) (v : T) (h : H) : setValue a v (sig d t h) = sigR d t (setValue a v h) := by
  unfold setValue; sig_simp
  cases ((h.upd a fun x => { x with data := v }).nd a).kids <;> sig_simp [sig_clearOwner] <;> rfl
theorem sig_localName (h : H) (n : Nat) : localName (sig d t h) n = localName h n := by unfold localName; sig_simp
theorem sig_ensure (e : Nat) (h : H) : ensure e (sig d t h) = sig d t (ensure e h) := by unfold ensure; sig_simp; split <;> rfl
theorem sig_attrsOf (h : H) (e : Nat) : attrsOf (sig d t h) e = attrsOf h e := by unfold attrsOf; sig_simp
theorem sig_attrsNSOf (h : H) (e : Nat) : attrsNSOf (sig d t h) e = attrsNSOf h e := by unfold attrsNSOf; sig_simp
theorem sig_keyOf (h : H) (e : Nat) : keyOf (sig d t h) e = keyOf h e := by unfold keyOf; sig_simp [sig_localName]
theorem sig_putAttr (e a : Nat) (h : H) : putAttr e a (sig d t h) = sig d t (putAttr e a h) := by
  unfold putAttr; sig_simp [sig_clearId, sig_ensure, sig_attrsOf, sig_attrsNSOf, sig_keyOf]
theorem sig_newText (ty : Nat) {h : H} (hd : d < h.top) : newText ty (sig d t h) = ((newText ty h).1, sig d t (newText ty h).2) := sig_alloc _ hd
theorem sig_newAttr (q : T) (ns loc pre : Option T) {h : H} (hd : d < h.top) : newAttr q ns loc pre (sig d t h) = ((newAttr q ns loc pre h).1, sig d t (newAttr q ns loc pre h).2) := by
  unfold newAttr; rw [sig_alloc _ hd]; dsimp only; rw [sig_newText 3 (show d < h.top + 1 by omega)]; dsimp only
  sig_simp

/-! ### The steps of the builder -/
/-- A step that does not see the field, and makes no node with the number d -/
def Sg (d : Nat) (t : Option T) (f : B → S) : Prop := ∀ s, d < s.h.top → f (sigB d t s) = sigS d t (f s) ∧ s.h.top ≤ (f s).2.h.top
def Rg {α : Type} (d : Nat) (t : Option T) (f : H → R α) : Prop := ∀ h, d < h.top → f (sig d t h) = sigR d t (f h) ∧ h.top ≤ (f h).2.top
theorem Sg.ok : Sg d t Xb.ok := fun s h => ⟨rfl, Nat.le_refl _⟩
theorem Sg.andThen {f g : B → S} (F : Sg d t f) (G : Sg d t g) : Sg d t fun s => andThen (f s) g := fun s h => by
  obtain ⟨e, l⟩ := F s h
  dsimp only; rw [e]
  generalize f s = r at l
  obtain ⟨a, u⟩ := r
  cases a with
  | error e => exact ⟨rfl, l⟩
  | ok x => exact ⟨(G u (by simp only at l; omega)).1, Nat.le_trans l (G u (by simp only at l; omega)).2⟩
theorem Rg.bnd {α β : Type} {f : H → R α} {g : α → H → R β} (F : Rg d t f) (G : ∀ a, Rg d t (g a)) : Rg d t fun h => bnd (f h) g := fun h hd => by
  obtain ⟨e, l⟩ := F h hd
  dsimp only; rw [e]
  generalize f h = r at l
  obtain ⟨a, u⟩ := r
  cases a with
  | error e => exact ⟨rfl, l⟩
  | ok x => exact ⟨(G x u (by simp only at l; omega)).1, Nat.le_trans l (G x u (by simp only at l; omega)).2⟩
theorem Rg.ite {α : Type} {p : Prop} [Decidable p] {f g : H → R α} (F : Rg d t f) (G : Rg d t g) : Rg d t fun h => if p then f h else g h := fun h hd => by dsimp only; split; exact F h hd; exact G h hd
theorem Sg.ite {p : Prop} [Decidable p] {f g : B → S} (F : Sg d t f) (G : Sg d t g) : Sg d t fun s => if p then f s else g s := fun h hd => by dsimp only; split; exact F h hd; exact G h hd
theorem Rg.fail {α : Type} (e : E) : Rg d t fun h => ((.error e, h) : R α) := fun h _ => ⟨rfl, Nat.le_refl _⟩
theorem Rg.pure {α : Type} (a : α) : Rg d t fun h => ((.ok a, h) : R α) := fun h _ => ⟨rfl, Nat.le_refl _⟩
theorem top_clearId (n : Nat) (h : H) : (clearId n h).top = h.top := by unfold clearId; split; rfl; split <;> rfl
theorem top_clearIf (b : Bool) (n : Nat) (h : H) : (clearIf b n h).top = h.top := by unfold clearIf; split; exact top_clearId _ _; rfl
theorem top_append (p c : Nat) (h : H) : (appendRaw p c h).top = h.top := by unfold appendRaw; cases (h.nd p).kids.getLast? <;> rfl
theorem top_remove (p c : Nat) (h : H) : (removeChild p c h).2.top = h.top := by
  have h1 : ∀ (h : H) a v, (h.oPrev a v).top = h.top := fun h a v => by cases a <;> rfl
  have h2 : ∀ (h : H) a v, (h.oNext a v).top = h.top := fun h a v => by cases a <;> rfl
  unfold removeChild docRemove nodeRemove; dsimp only
  repeat' split
  all_goals first | rfl | simp only [H.sParent, H.sPrev, H.sNext, H.sKids, upd_top, top_clearIf, h1, h2]
theorem top_clearOwner (a : Nat) (h : H) : (clearOwner a h).top = h.top := by unfold clearOwner; split; exact top_clearId _ _; rfl
theorem top_setValue (a : Nat) (v : T) (h : H) : (setValue a v h).2.top = h.top := by
  unfold setValue; dsimp only; split; rfl; simp only [upd_top, top_clearOwner]
theorem top_ensure (e : Nat) (h : H) : (ensure e h).top = h.top := by unfold ensure; split <;> rfl
theorem top_putAttr (e a : Nat) (h : H) : (putAttr e a h).top = h.top := by unfold putAttr; simp only [sAttrs, sAttrsNS, upd_top, top_ensure, top_clearId]
theorem top_newAttr (q : T) (ns loc pre : Option T) (h : H) : (newAttr q ns loc pre h).2.top = h.top + 2 := rfl
theorem rg_remove (p c : Nat) : Rg d t (removeChild p c) := fun h _ => ⟨sig_remove p c h, Nat.le_of_eq (top_remove p c h).symm⟩
theorem rg_setValue (a : Nat) (v : T) : Rg d t (setValue a v) := fun h _ => ⟨sig_setValue a v h, Nat.le_of_eq (top_setValue a v h).symm⟩
theorem rg_tail {f : H → H} (h1 : ∀ h, f (sig d t h) = sig d t (f h)) (h2 : ∀ h, (f h).top = h.top) : Rg d t fun h => ((.ok (), f h) : R Unit) := fun h _ => ⟨by dsimp only; rw [h1]; rfl, Nat.le_of_eq (h2 h).symm⟩
theorem Rg.at {α : Type} {f : H → R α} (F : Rg d t f) {g h : H} (hd : d < g.top) (hg : h.top ≤ g.top) : f (sig d t g) = sigR d t (f g) ∧ h.top ≤ (f g).2.top := ⟨(F g hd).1, Nat.le_trans hg (F g hd).2⟩
theorem rg_addAttr (dc e : Nat) (q : T) (ns loc pre : Option T) (v : T) : Rg d t (addAttr dc e q ns loc pre v) := fun h hd => by
  unfold addAttr; rw [sig_newAttr _ _ _ _ hd]; dsimp only
  exact ((rg_setValue h.top v).bnd fun _ => rg_tail (f := fun g => putAttr e h.top (g.upd h.top fun x => { x with doc := some dc })) (fun h => by sig_simp [sig_putAttr]) fun h => top_putAttr _ _ _).at (h := h) (g := (newAttr q ns loc pre h).2) (by rw [top_newAttr]; omega) (by rw [top_newAttr]; omega)
theorem rg_addAttrU (dc e : Nat) (q : T) (ns loc pre : Option T) (v : Option T) : Rg d t (addAttrU dc e q ns loc pre v) := fun h hd => by
  cases v with
  | some v => exact rg_addAttr dc e q ns loc pre v h hd
  | none =>
    unfold addAttrU
    exact ((rg_addAttr dc e q ns loc pre []).bnd fun _ => rg_tail (f := noteNone h.top) (fun g => by unfold noteNone; sig_simp) fun g => rfl) h hd
theorem rg_attrs0 (dc e : Nat) : ∀ l, Rg d t (attrs0 dc e l)
  | [] => Rg.pure ()
  | (n, v) :: r => (rg_addAttr dc e n none none none v).bnd fun _ => rg_attrs0 dc e r
theorem rg_attrsD (dc e : Nat) : ∀ l, Rg d t (attrsD dc e l)
  | [] => Rg.pure ()
  | (p, u) :: r => by
    intro h hd; unfold attrsD
    refine Rg.bnd (f := fun h => match p with
      | some (c :: p) => addAttrU dc e (cs "xmlns:" ++ c :: p) (some xmlnsURI) (some (c :: p)) (some (cs "xmlns")) u h
      | _ => addAttrU dc e (cs "xmlns") (some xmlnsURI) (some (cs "xmlns")) none u h) ?_ (fun _ => rg_attrsD dc e r) h hd
    split <;> exact rg_addAttrU _ _ _ _ _ _ _
theorem rg_addAttrN (dc e : Nat) (q : T) (ns loc pre : Option T) (v : T) : Rg d t (addAttrN dc e q ns loc pre v) := fun h hd => by
  unfold addAttrN; rw [sig_newAttr _ _ _ _ hd]; dsimp only
  sig_simp [sig_attrsOf, sig_attrsNSOf]
  exact ((rg_setValue h.top v).bnd fun _ => rg_tail (f := fun g => g.upd h.top fun x => { x with owner := some e }) (fun h => by sig_simp) fun h => rfl).at (h := h) (by simp only [upd_top, top_newAttr]; omega) (by simp only [upd_top, top_newAttr]; omega)
theorem rg_attrsN (dc e : Nat) : ∀ l, Rg d t (attrsN dc e l)
  | [] => Rg.pure ()
  | (n, v) :: r => by
    intro h hd; unfold attrsN
    refine Rg.bnd (f := fun h => if 32 ∈ n then match nsName n with
        | .ok (u, l, p, q) => addAttrN dc e q (some u) (some l) p v h
        | .error x => (.error x, h)
      else addAttrN dc e n none (some n) none v h) ?_ (fun _ => rg_attrsN dc e r) h hd
    split
    · split
      · exact rg_addAttrN _ _ _ _ _ _ _
      · exact Rg.fail _
    · exact rg_addAttrN _ _ _ _ _ _ _
theorem rg_dropAll (e : Nat) : ∀ l, Rg d t (dropAll e l)
  | [] => Rg.pure ()
  | k :: r => (rg_remove e k).bnd fun _ => rg_dropAll e r

/-- An operation on the heap that looks at the other fields of the builder -/
theorem sg_lift {α : Type} {f : B → H → R α} (F : ∀ s, Rg d t (f s)) (hf : ∀ s h, f { s with h := h } = f s) : Sg d t fun s => lift (f s s.h) s := fun s hd => by
  obtain ⟨a, l⟩ := F s s.h hd
  refine ⟨?_, l⟩
  dsimp only; unfold lift
  rw [show f (sigB d t s) = f s from hf s _, show (sigB d t s).h = sig d t s.h from rfl, a]; rfl
theorem sg_put (n : B → Nat) (hn : ∀ s h, n { s with h := h } = n s) : Sg d t fun s => put (n s) s := fun s hd => by
  dsimp only; unfold put
  rw [show n (sigB d t s) = n s from hn s _, show (sigB d t s).cur = s.cur from rfl]
  cases s.cur with
  | none => exact ⟨rfl, Nat.le_refl _⟩
  | some c => dsimp only; exact ⟨by rw [show (sigB d t s).h = sig d t s.h from rfl, sig_append]; rfl, Nat.le_of_eq (top_append _ _ _).symm⟩
theorem put_at (n : Nat) {s : B} {k : Nat} (hd : d < s.h.top) (hk : k ≤ s.h.top) : put n (sigB d t s) = sigS d t (put n s) ∧ k ≤ (put n s).2.h.top := by
  have := sg_put (d := d) (t := t) (fun _ => n) (fun _ _ => rfl) s hd; exact ⟨this.1, Nat.le_trans hk this.2⟩

/-! ### The callbacks, without a filter -/
theorem sg_judge {o : Opt} (hf : o.flt = none) (n : Nat) : Sg d t (judge o n) := by unfold judge; rw [hf]; exact Sg.ok
theorem at_then {f g : B → S} (F : Sg d t f) (G : Sg d t g) {u : B} {k : Nat} (hd : d < u.h.top) (hk : k ≤ u.h.top) : andThen (f (sigB d t u)) g = sigS d t (andThen (f u) g) ∧ k ≤ (andThen (f u) g).2.h.top :=
  ⟨((F.andThen G) u hd).1, Nat.le_trans hk ((F.andThen G) u hd).2⟩
theorem put_sg (n : Nat) : Sg d t (put n) := sg_put (fun _ => n) (fun _ _ => rfl)
theorem Sg.at {f : B → S} (F : Sg d t f) {u : B} {k : Nat} (hd : d < u.h.top) (hk : k ≤ u.h.top) : f (sigB d t u) = sigS d t (f u) ∧ k ≤ (f u).2.h.top := ⟨(F u hd).1, Nat.le_trans hk (F u hd).2⟩
theorem sig_leaf (x : Nd) (dc : Nat) {h : H} (hd : d < h.top) : withDoc dc (alloc x (sig d t h)) = ((withDoc dc (alloc x h)).1, sig d t (withDoc dc (alloc x h)).2) := by
  rw [sig_alloc _ hd]; unfold withDoc; sig_simp
theorem sg_com {o : Opt} (hf : o.flt = none) (x : T) : Sg d t (onCom o x) := fun s hd => by
  unfold onCom createComment; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_leaf _ _ hd]
  exact at_then (u := { s with h := _ }) (put_sg _) (sg_judge hf _) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem sg_pi {o : Opt} (hf : o.flt = none) (y x : T) : Sg d t (onPi o y x) := fun s hd => by
  unfold onPi createProcessingInstruction; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_leaf _ _ hd]
  exact at_then (u := { s with h := _ }) (put_sg _) (sg_judge hf _) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem sg_text (x : T) : Sg d t (text x) := fun s hd => by
  unfold text; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_newText _ hd]; dsimp only; sig_simp
  exact (put_sg _).at (u := { s with h := _ }) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem last_sig (s : B) : last (sigB d t s) = last s := by
  unfold last; rw [show (sigB d t s).cur = s.cur from rfl]; cases s.cur with
  | none => rfl
  | some c => dsimp only; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_kids]
theorem sg_onText (x : T) : Sg d t (onText x) := fun s hd => by
  unfold onText; rw [last_sig]
  cases last s with
  | none => exact sg_text x s hd
  | some l =>
    dsimp only
    rw [show (sigB d t s).h = sig d t s.h from rfl]; sig_simp
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact sg_text x s hd
theorem sg_cdata (x : T) : Sg d t fun s => let (n, h) := createCDATASection s.doc x s.h; put n { s with h := h, cont := true } := fun s hd => by
  dsimp only; unfold createCDATASection
  rw [show (sigB d t s).h = sig d t s.h from rfl, sig_newText _ hd]; dsimp only; unfold withDoc; sig_simp
  exact (put_sg _).at (u := { s with h := _, cont := true }) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem sg_onTextC (x : T) : Sg d t (onTextC x) := fun s hd => by
  unfold onTextC; dsimp only; rw [last_sig, show (sigB d t s).cd = s.cd from rfl, show (sigB d t s).cont = s.cont from rfl]
  split
  · split
    · cases last s with
      | none => exact ⟨rfl, Nat.le_refl _⟩
      | some l =>
        dsimp only
        rw [show ((sigB d t s).h.nd l).ty = (s.h.nd l).ty from sig_ty _ _ _ _]
        split
        · unfold appendData; rw [show (sigB d t s).h = sig d t s.h from rfl]; sig_simp; exact ⟨rfl, Nat.le_refl _⟩
        · exact sg_cdata x s hd
    · exact sg_cdata x s hd
  · exact sg_onText x s hd
theorem docElem_sig (s : B) (p : Nat) : docElem (sigB d t s).h p = docElem s.h p := sig_docElem _ _
theorem sg_el0 {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) : Sg d t (el0 o n l) := fun s hd => by
  have G : ∀ e, Sg d t fun s => andThen (lift (attrs0 s.doc e l s.h) s) fun s => if docElem s.h s.doc = some e then Xb.ok s else finStart o e s := fun e =>
    Sg.andThen (sg_lift (f := fun s h => attrs0 s.doc e l h) (fun s => rg_attrs0 _ _ l) fun _ _ => rfl) fun v hv => by
      rw [docElem_sig]; unfold finStart; rw [hf]; simp only [ite_self]; exact Sg.ok v hv
  unfold el0 createElement newElement; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_leaf _ _ hd]
  exact at_then (u := { s with h := _ }) (put_sg _) (fun u hu => G s.h.top { u with cur := some s.h.top } hu) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem sg_elN (n : T) (l : List (T × T)) : Sg d t (elN n l) := fun s hd => by
  have G1 : ∀ e, Sg d t fun s => if l = [] then Xb.ok { s with nsq := [] } else lift (attrsN s.doc e l (ensure e s.h)) { s with nsq := [] } := fun e v hv => by
    dsimp only
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · rw [show (sigB d t v).h = sig d t v.h from rfl, sig_ensure]
      have R := (rg_attrsN (d := d) (t := t) v.doc e l).at (g := ensure e v.h) (h := v.h) (by rw [top_ensure]; exact hv) (by rw [top_ensure]; exact Nat.le_refl _)
      unfold lift; rw [show (sigB d t v).doc = v.doc from rfl, R.1]; exact ⟨rfl, R.2⟩
  have G : ∀ e, Sg d t fun s => andThen (lift (attrsD s.doc e s.nsq s.h) s) fun s => if l = [] then Xb.ok { s with nsq := [] } else lift (attrsN s.doc e l (ensure e s.h)) { s with nsq := [] } := fun e =>
    Sg.andThen (sg_lift (f := fun s h => attrsD s.doc e s.nsq h) (fun s => rg_attrsD _ _ _) fun _ _ => rfl) (G1 e)
  unfold elN
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · unfold newElement; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_alloc _ hd]; dsimp only; sig_simp
    exact at_then (u := { s with h := _ }) (put_sg _) (fun u hu => G s.h.top { u with cur := some s.h.top } hu) (show d < s.h.top + 1 by omega) (Nat.le_succ s.h.top)
theorem sg_dropWhite (o : Opt) (e : Nat) (i : Info) : Rg d t (dropWhite o e i) := fun h hd => by
  unfold dropWhite; sig_simp
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · exact rg_dropAll e _ h hd
theorem sg_finEnd {o : Opt} (hf : o.flt = none) (e : Nat) : Sg d t (finEnd o e) := fun s hd => by
  unfold finEnd; rw [hf, show (sigB d t s).finE = s.finE from rfl, show ((sigB d t s).h.nd e).name = (s.h.nd e).name from sig_name _ _ _ _, show (sigB d t s).info = s.info from rfl]
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · cases getInfo (s.h.nd e).name s.info with
    | none => exact ⟨rfl, Nat.le_refl _⟩
    | some i => exact ((sg_lift (f := fun _ h => dropWhite o e i h) (fun _ => sg_dropWhite o e i) fun _ _ => rfl).andThen (g := Xb.ok) Sg.ok) s hd
theorem sg_stopBase {o : Opt} (hf : o.flt = none) (n : T) : Sg d t (stopBase o n) := fun s hd => by
  unfold stopBase; rw [show (sigB d t s).cur = s.cur from rfl]
  cases s.cur with
  | none => exact ⟨rfl, Nat.le_refl _⟩
  | some e =>
    dsimp only
    rw [show (sigB d t s).h = sig d t s.h from rfl, sig_parent, sig_ns, sig_name, sig_pre, sig_localName]
    have F := sg_finEnd (d := d) (t := t) hf e { s with cur := (s.h.nd e).parent } hd
    repeat' split
    all_goals first | exact F | exact ⟨rfl, Nat.le_refl _⟩
theorem sg_elBase {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) : Sg d t (elBase o n l) := fun s hd => by
  unfold elBase; rw [show (sigB d t s).first = s.first from rfl]; dsimp only
  cases s.first <;> cases o.ns
  · exact sg_el0 hf n l s hd
  · exact sg_elN n l s hd
  · exact sg_el0 hf n l { s with first := false, finE := _ } hd
  · exact sg_elN n l { s with first := false, finE := _ } hd
theorem sg_onStart {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) : ∀ c, Sg d t (onStart o n l c)
  | [] => fun s hd => sg_elBase hf n l { s with crut := [] } hd
  | (false, k) :: r => fun s hd => ⟨rfl, Nat.le_refl _⟩
  | (true, k) :: r => fun s hd => ((sg_onStart hf n l r).andThen (g := fun u => Xb.ok { u with crut := u.crut.take (u.crut.length - r.length) ++ (true, if u.cur ≠ s.cur then k + 1 else k) :: u.crut.drop (u.crut.length - r.length) }) fun u hu => ⟨rfl, Nat.le_refl _⟩) s hd
theorem sg_onStop {o : Opt} (hf : o.flt = none) (n : T) : ∀ c, Sg d t (onStop o n c)
  | [] => fun s hd => sg_stopBase hf n { s with crut := [] } hd
  | (false, 0) :: r => fun s hd => ⟨rfl, Nat.le_refl _⟩
  | (false, k + 1) :: r => fun s hd => ⟨rfl, Nat.le_refl _⟩
  | (true, 0) :: r => fun s hd => ⟨rfl, Nat.le_refl _⟩
  | (true, k + 1) :: r => fun s hd => ((sg_onStop hf n r).andThen (g := fun u => Xb.ok { u with crut := (true, k) :: u.crut }) fun u hu => ⟨rfl, Nat.le_refl _⟩) s hd
theorem hasDt_sig (s : B) : hasDt (sigB d t s) = hasDt s := by unfold hasDt; rw [show (sigB d t s).h = sig d t s.h from rfl, sig_doctype]; rfl
theorem sg_startDt {o : Opt} (hf : o.flt = none) (n : T) (y p : Option T) (b : Bool) : Sg d t (onStartDt o n y p b) := fun s hd => by
  unfold onStartDt createDocumentType; rw [hf, show (sigB d t s).h = sig d t s.h from rfl, sig_alloc _ hd]; dsimp only; sig_simp [sig_append]
  have l : s.h.top ≤ (((appendRaw s.doc s.h.top (((alloc { ty := 10, name := (nssplit n).2, pub := p, sys := y, noName := decide (n = []) } s.h).2).upd s.h.top fun x => { x with doc := some s.doc }))).upd s.doc fun x => { x with doctype := some s.h.top }).top := by
    rw [upd_top, top_append]; exact Nat.le_succ _
  cases b
  · exact ⟨rfl, l⟩
  · exact ⟨rfl, l⟩
theorem sg_on {o : Opt} (hf : o.flt = none) (e : Ev) : Sg d t (on o e) := fun s hd => by
  have K : ∀ {p : Prop} [Decidable p] {f : B → S}, Sg d t f → (if p then f (sigB d t s) else Xb.ok (sigB d t s)) = sigS d t (if p then f s else Xb.ok s) ∧ s.h.top ≤ (if p then f s else Xb.ok s).2.h.top := fun F => (Sg.ite F Sg.ok) s hd
  have T : ∀ {f : B → B}, (∀ s, f (sigB d t s) = sigB d t (f s)) → (∀ s, (f s).h.top = s.h.top) → Sg d t fun s => Xb.ok (f s) := fun h1 h2 s _ => ⟨by dsimp only; rw [h1]; rfl, Nat.le_of_eq (h2 s).symm⟩
  cases e with
  | xmlDecl v e a =>
    refine ⟨?_, Nat.le_refl _⟩
    show onXmlDecl v e a (sigB d t s) = _
    unfold onXmlDecl; rw [show (sigB d t s).h = sig d t s.h from rfl]; sig_simp; rfl
  | startDt n y p b => exact sg_startDt hf n y p b s hd
  | endDt => exact K (f := onEndDt o) (T (fun _ => rfl) fun _ => rfl)
  | entity n b v y p nt =>
    refine K (f := onEntity o ⟨n, p, y, nt, v⟩ b) fun s _ => ?_
    unfold onEntity; rw [hasDt_sig, hf]; dsimp only
    repeat' split
    all_goals exact ⟨rfl, Nat.le_refl _⟩
  | «notation» n y p =>
    refine K (f := onNotation o ⟨n, p, y, none, none⟩) fun s _ => ?_
    unfold onNotation; rw [hasDt_sig, hf]
    split <;> exact ⟨rfl, Nat.le_refl _⟩
  | elDecl n x =>
    show onElDecl n x (sigB d t s) = sigS d t (onElDecl n x s) ∧ s.h.top ≤ (onElDecl n x s).2.h.top
    unfold onElDecl; rw [show (sigB d t s).info = s.info from rfl]
    cases getInfo n s.info with
    | none => exact ⟨rfl, Nat.le_refl _⟩
    | some i => dsimp only; split <;> exact ⟨rfl, Nat.le_refl _⟩
  | attDecl a b c x r => exact ⟨rfl, Nat.le_refl _⟩
  | nsDecl p u => exact K (T (f := fun s => { s with nsq := s.nsq ++ [(p, u)] }) (fun _ => rfl) fun _ => rfl)
  | start n l => exact sg_onStart hf n l s.crut s hd
  | stop n => exact sg_onStop hf n s.crut s hd
  | text x => exact K (f := fun s => if o.cdata = true then onTextC x s else onText x s) (Sg.ite (sg_onTextC x) (sg_onText x))
  | cdOn => exact K (T (f := fun s => { s with cd := true, cont := false }) (fun _ => rfl) fun _ => rfl)
  | cdOff => exact K (T (f := fun s => { s with cd := false, cont := false }) (fun _ => rfl) fun _ => rfl)
  | com x => exact K (sg_com hf x)
  | pi x y => exact K (sg_pi hf x y)
  | bad e => exact ⟨rfl, Nat.le_refl _⟩
/-- The calls of the parser do not see the field, whatever they are. -/
theorem sg_run {o : Opt} (hf : o.flt = none) : ∀ l, Sg d t (run o l)
  | [] => Sg.ok
  | e :: r => (sg_on hf e).andThen (sg_run hf r)
end PyLean.TextLibs.Dom.Xb
