import PyLean.Pickle.DecStack

/-!
The opcodes that fill containers, in step: `APPEND`, `APPENDS` (`do_append`,
`Modules/_pickle.c:6787-6874`; `Lib/pickle.py:1803-1825`), `SETITEM`, `SETITEMS`
(`do_setitems`, :6877-6924; :1828-1840), `DICT` (:6133-6162; :1611-1615).
-/

namespace PyLean.Pickle

open PyLean

/-! ## Object operations -/

theorem append_ext {h : Heap} {lst : DV} (v : DV) (he : hasExtend h lst = true) :
    appendTo h lst v = extendObj h lst [v] := by
  cases lst with
  | ref a =>
    simp only [hasExtend] at he
    simp only [appendTo, extendObj]
    cases hg : h.get a with
    | list xs => rfl
    | bytearray b => simp only [bytesOfItems]; cases byteValue h v <;> rfl
    | dict _ => rw [hg] at he; simp at he
    | set _ => rw [hg] at he; simp at he
  | _ => simp [hasExtend] at he

theorem append_noext {h : Heap} {lst : DV} (v : DV) (he : hasExtend h lst = false) :
    ∃ e, appendTo h lst v = .error e := by
  cases lst with
  | ref a =>
    simp only [hasExtend] at he
    simp only [appendTo]
    cases hg : h.get a with
    | list xs => rw [hg] at he; simp at he
    | bytearray b => rw [hg] at he; simp at he
    | dict _ => exact ⟨_, rfl⟩
    | set _ => exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem dictBuild_even (h : Heap) : ∀ (l : List DV) (acc : List (DV × DV)), l.length % 2 = 0 →
    dictBuild h acc l = cDictBuild h acc l
  | [], _, _ => rfl
  | [_], _, hl => by simp at hl
  | k :: v :: r, acc, hl => by
    show (dictSet h acc k v >>= fun a => dictBuild h a r) = (dictSet h acc k v >>= fun a => cDictBuild h a r)
    cases dictSet h acc k v with
    | error e => rfl
    | ok a => exact dictBuild_even h r a (by simp at hl; omega)

theorem dictBuild_odd (h : Heap) : ∀ (l : List DV) (acc : List (DV × DV)), l.length % 2 = 1 →
    ∃ e, dictBuild h acc l = .error e
  | [], _, hl => by simp at hl
  | [_], _, _ => ⟨_, rfl⟩
  | k :: v :: r, acc, hl => by
    show ∃ e, (dictSet h acc k v >>= fun a => dictBuild h a r) = .error e
    cases dictSet h acc k v with
    | error e => exact ⟨e, rfl⟩
    | ok a => exact dictBuild_odd h r a (by simp at hl; omega)

theorem setitemsGo_even (d : DV) : ∀ (l : List DV) (h : Heap), l.length % 2 = 0 →
    setitemsGo d h l = cSetitemsGo d h l
  | [], _, _ => rfl
  | [_], _, hl => by simp at hl
  | k :: v :: r, h, hl => by
    show (setItem h d k v >>= fun a => setitemsGo d a r) = (setItem h d k v >>= fun a => cSetitemsGo d a r)
    cases setItem h d k v with
    | error e => rfl
    | ok a => exact setitemsGo_even d r a (by simp at hl; omega)

theorem setitemsGo_odd (d : DV) : ∀ (l : List DV) (h : Heap), l.length % 2 = 1 →
    ∃ e, setitemsGo d h l = .error e
  | [], _, hl => by simp at hl
  | [_], _, _ => ⟨_, rfl⟩
  | k :: v :: r, h, hl => by
    show ∃ e, (setItem h d k v >>= fun a => setitemsGo d a r) = .error e
    cases setItem h d k v with
    | error e => exact ⟨e, rfl⟩
    | ok a => exact setitemsGo_odd d r a (by simp at hl; omega)

/-! ## Runs of the shared pieces -/

theorem pyRun_get (p : PySt) : (get : PyM PySt).run p = .ok (p, p) := rfl

theorem pyLift_run {α : Type} (r : Py α) (p : PySt) :
    (pyLift r).run p = (match r with | .ok a => .ok (a, p) | .error e => .error e) := by
  cases r <;> rfl

theorem cLift_run {α : Type} (r : Py α) (c : CSt) :
    (cLift r).run c = (match r with | .ok a => .ok (a, c) | .error e => .error e) := by
  cases r <;> rfl

/-- The heap update both sides end with, from related states. -/
theorem sim_liftHeap (r : Py Heap) :
    HSim (do setHeap (← pyLift r)) (do cSetHeap (← cLift r)) :=
  MSim.bind (dsim_lift r) (fun a b hab => by subst hab; exact sim_setHeap _) (fun _ => keeps_setHeap _)

/-- The tail of `do_append` once the items are off the stack. -/
def cAppTail (h : Heap) (lst : DV) (items : List DV) : CM Unit :=
  if hasExtend h lst then do cSetHeap (← cLift (extendObj h lst items))
  else
    match lst with
    | .glob _ => cThrow (excluded "global as APPEND target")
    | _ => cThrow (attributeError s!"'{lst.typeName h}' object has no attribute 'append'")

theorem cDoAppend_run (c : CSt) (k : Nat) (h1 : cFence c < k) (h2 : k ≤ c.stack.length) :
    (cDoAppend k).run c = (cAppTail c.heap (c.stack.getD (c.stack.length - k) .none) (splitAt c k).1).run
      { c with stack := (splitAt c k).2 } := by
  unfold cDoAppend
  rw [cRun_get_bind]
  rw [if_neg (by omega)]
  rfl

theorem pyExtend_err {lst : DV} {items : List DV} {p : PySt} (he : hasExtend p.heap lst = false) :
    ∃ e, (pyExtendItems lst items).run p = .error e := by
  unfold pyExtendItems
  rw [pyRun_get_bind, if_neg (by simp [he])]
  split <;> exact ⟨_, rfl⟩

theorem cAppTail_err {h : Heap} {lst : DV} {items : List DV} {c : CSt} (he : hasExtend h lst = false) :
    ∃ e, (cAppTail h lst items).run c = .error e := by
  unfold cAppTail
  rw [if_neg (by simp [he])]
  split <;> exact ⟨_, rfl⟩

/-- `pyExtendItems` against the tail of `do_append`, from related states. -/
theorem sim_extend (lst : DV) (items : List DV) :
    MSim (fun _ _ => True) (pyExtendItems lst items) (get >>= fun s => cAppTail s.heap lst items) := by
  intro p c h
  rw [cRun_get_bind, h.heap]
  cases he : hasExtend p.heap lst with
  | false => exact dout_cerr (cAppTail_err he) (pyExtend_err he)
  | true =>
    have hp : (pyExtendItems lst items).run p = (do setHeap (← pyLift (extendObj p.heap lst items))).run p := by
      unfold pyExtendItems
      rw [pyRun_get_bind, if_pos he]
    have hc : (cAppTail p.heap lst items).run c = (do cSetHeap (← cLift (extendObj p.heap lst items))).run c := by
      unfold cAppTail; rw [if_pos he]
    rw [hp, hc]
    exact sim_liftHeap _ p c h

/-! ## APPENDS and APPEND -/

theorem sim_appends : HSim pyLoadAppends cLoadAppends := by
  intro p c h
  unfold pyLoadAppends cLoadAppends
  rw [pyRun_bind, cRun_bind]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, he⟩ := pyPopMark_err hm
    obtain ⟨e2, he2⟩ := marker_err h hm
    rw [he, he2]; trivial
  | cons m r =>
    rw [pyPopMark_ok hm, marker_ok h hm]
    simp only
    have hdr := h.popMark hm
    have hcs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
    have hfn : cFence { c with marks := marksOf r } = r.flatten.length := by
      unfold cFence; cases r with
      | nil => rfl
      | cons a b => simp [marksOf]
    rw [pyRun_bind]
    cases m with
    | nil =>
      have hp : ∃ e, pyTop.run { p with stack := [], metastack := r } = .error e := pyTop_err rfl
      obtain ⟨e, he⟩ := hp
      rw [he]
      refine dout_cerr ?_ ⟨e, rfl⟩
      obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) { c with marks := marksOf r }
      refine ⟨e2, ?_⟩
      unfold cDoAppend
      rw [cRun_get_bind, if_pos (by right; simp [hfn])]
      exact he2
    | cons l m' =>
      rw [pyTop_ok rfl]
      simp only
      have h1 : cFence { c with marks := marksOf r } < (l :: m' ++ r.flatten).length := by
        rw [hfn]; simp only [List.length_append, List.length_cons]; omega
      have h2 : (l :: m' ++ r.flatten).length ≤ ({ c with marks := marksOf r } : CSt).stack.length := by
        show _ ≤ c.stack.length
        rw [hcs]; simp
      rw [cDoAppend_run _ _ h1 h2, splitAt_mark h hm]
      have hl : ({ c with marks := marksOf r } : CSt).stack.getD
          (({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length) .none = l := by
        show c.stack.getD (c.stack.length - _) .none = l
        rw [hcs, List.length_append]
        rw [show p.stack.length + (l :: m' ++ r.flatten).length - (l :: m' ++ r.flatten).length = p.stack.length
          by omega]
        simp
      rw [hl]
      have := sim_extend l p.stack.reverse _ _ hdr
      rw [cRun_get_bind] at this
      exact this

theorem cLoadAppend_run (c : CSt) (hg : ¬ ((c.stack.length : Int) - 1 ≤ cFence c)) :
    cLoadAppend.run c = (cDoAppend (c.stack.length - 1 : Int)).run c := by
  unfold cLoadAppend
  rw [cRun_get_bind, if_neg hg]

theorem sim_append : HSim pyLoadAppend cLoadAppend := by
  intro p c h
  have hf := fence_eq h
  have hl := len_eq h
  unfold pyLoadAppend
  rw [pyRun_bind]
  match hs : p.stack with
  | [] =>
    obtain ⟨e, he⟩ := pyPop_err hs
    rw [he]
    refine dout_cerr ?_ ⟨e, rfl⟩
    have hle : (c.stack.length : Int) - 1 ≤ cFence c := by rw [hl, hf, hs]; simp only [List.length_nil, List.length_cons, List.length_append]; omega
    obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) c
    exact ⟨e2, by unfold cLoadAppend; rw [cRun_get_bind, if_pos hle]; exact he2⟩
  | [v] =>
    rw [pyPop_ok hs]
    simp only
    rw [pyRun_bind]
    obtain ⟨e, he⟩ := pyTop_err (p := { p with stack := [] }) rfl
    rw [he]
    refine dout_cerr ?_ ⟨e, rfl⟩
    have hle : (c.stack.length : Int) - 1 ≤ cFence c := by rw [hl, hf, hs]; simp only [List.length_nil, List.length_cons, List.length_append]; omega
    obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) c
    exact ⟨e2, by unfold cLoadAppend; rw [cRun_get_bind, if_pos hle]; exact he2⟩
  | v :: w :: r =>
    rw [pyPop_ok hs]
    simp only
    rw [pyRun_bind, pyTop_ok (p := { p with stack := w :: r }) rfl]
    simp only
    have hg : ¬ ((c.stack.length : Int) - 1 ≤ cFence c) := by rw [hl, hf, hs]; simp only [List.length_nil, List.length_cons, List.length_append]; omega
    have hcs : c.stack = v :: w :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
    have e1 : ((c.stack.length : Int) - 1) = ((c.stack.length - 1 : Nat) : Int) := by
      rw [hcs]; simp
    rw [cLoadAppend_run c hg, e1]
    have h1 : cFence c < c.stack.length - 1 := by rw [hl, hf, hs]; simp only [List.length_nil, List.length_cons, List.length_append]; omega
    have h2 : c.stack.length - 1 ≤ c.stack.length := by omega
    rw [cDoAppend_run c _ h1 h2]
    have hsp : splitAt c (c.stack.length - 1) = ([v], w :: (r ++ p.metastack.flatten)) := by
      unfold splitAt
      rw [hcs]; simp
    have hgd : c.stack.getD (c.stack.length - (c.stack.length - 1)) .none = w := by
      rw [hcs]; simp
    rw [hsp, hgd]
    simp only
    have hdr : DR { p with stack := w :: r } { c with stack := w :: (r ++ p.metastack.flatten) } :=
      h.withStack _ _ rfl
    rw [pyRun_get_bind]
    simp only
    have hh : ({ c with stack := w :: (r ++ p.metastack.flatten) } : CSt).heap = p.heap := h.heap
    cases he : hasExtend p.heap w with
    | false =>
      obtain ⟨e, hp⟩ := append_noext (h := p.heap) v he
      rw [pyRun_bind, pyLift_run, hp]
      refine dout_cerr (cAppTail_err ?_) ⟨e, rfl⟩
      show hasExtend c.heap w = false
      rw [h.heap]; exact he
    | true =>
      rw [append_ext v he]
      have hc : (cAppTail c.heap w [v]).run { c with stack := w :: (r ++ p.metastack.flatten) } =
          (do cSetHeap (← cLift (extendObj p.heap w [v]))).run { c with stack := w :: (r ++ p.metastack.flatten) } := by
        unfold cAppTail; rw [h.heap, if_pos he]
      rw [hc]
      exact sim_liftHeap _ _ _ hdr

/-! ## SETITEMS, SETITEM -/

/-- The tail of `do_setitems` once the bounds hold. -/
def cSetTail (s : CSt) (x : Nat) : CM Unit :=
  if (s.stack.length - x) % 2 ≠ 0 then cThrow (unpicklingError "odd number of items for SETITEMS")
  else do
    let d := s.stack.getD (s.stack.length - x) .none
    let (items, rest) := splitAt s x
    let r := cSetitemsGo d s.heap items
    set { s with stack := rest }
    cSetHeap (← cLift r)

theorem cDoSetitems_run (c : CSt) (k : Nat) (h1 : cFence c < k) (h2 : k ≤ c.stack.length) :
    (cDoSetitems k).run c = (cSetTail c k).run c := by
  unfold cDoSetitems
  rw [cRun_get_bind, if_neg (by omega)]
  rfl

theorem cSetTail_odd (c : CSt) (k : Nat) (ho : (c.stack.length - k) % 2 ≠ 0) :
    ∃ e, (cSetTail c k).run c = .error e := by
  unfold cSetTail; rw [if_pos ho]; exact ⟨_, rfl⟩

theorem cSetTail_even (c : CSt) (k : Nat) (he : ¬ (c.stack.length - k) % 2 ≠ 0) :
    (cSetTail c k).run c = (do cSetHeap (← cLift (cSetitemsGo (c.stack.getD (c.stack.length - k) .none)
      c.heap (splitAt c k).1))).run { c with stack := (splitAt c k).2 } := by
  unfold cSetTail; rw [if_neg he]; rfl

theorem sim_setitems : HSim pyLoadSetitems cLoadSetitems := by
  intro p c h
  unfold pyLoadSetitems cLoadSetitems
  rw [pyRun_bind, cRun_bind]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, he⟩ := pyPopMark_err hm
    obtain ⟨e2, he2⟩ := marker_err h hm
    rw [he, he2]; trivial
  | cons m r =>
    rw [pyPopMark_ok hm, marker_ok h hm]
    simp only
    have hdr := h.popMark hm
    have hcs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
    have hfn : cFence { c with marks := marksOf r } = r.flatten.length := by
      unfold cFence; cases r with
      | nil => rfl
      | cons a b => simp [marksOf]
    rw [pyRun_bind]
    cases m with
    | nil =>
      obtain ⟨e, he⟩ := pyTop_err (p := { p with stack := [], metastack := r }) rfl
      rw [he]
      refine dout_cerr ?_ ⟨e, rfl⟩
      obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) { c with marks := marksOf r }
      refine ⟨e2, ?_⟩
      unfold cDoSetitems
      rw [cRun_get_bind, if_pos (by right; simp [hfn])]
      exact he2
    | cons l m' =>
      rw [pyTop_ok rfl]
      simp only
      have h1 : cFence { c with marks := marksOf r } < (l :: m' ++ r.flatten).length := by
        rw [hfn]; simp only [List.length_append, List.length_cons]; omega
      have h2 : (l :: m' ++ r.flatten).length ≤ ({ c with marks := marksOf r } : CSt).stack.length := by
        show _ ≤ c.stack.length
        rw [hcs]; simp
      rw [cDoSetitems_run _ _ h1 h2]
      have hlen : ({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length
          = p.stack.length := by
        show c.stack.length - _ = _
        rw [hcs, List.length_append]; omega
      rw [pyRun_get_bind]
      simp only
      by_cases ho : p.stack.length % 2 ≠ 0
      · have ho' : ({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length
            % 2 ≠ 0 ∨ True := Or.inr trivial
        have hodd : (({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length)
            % 2 ≠ 0 := by rw [hlen]; exact ho
        obtain ⟨e, hpe⟩ := setitemsGo_odd l p.stack.reverse p.heap (by simp; omega)
        rw [pyRun_bind, pyLift_run, hpe]
        exact dout_cerr (cSetTail_odd _ _ hodd) ⟨_, rfl⟩
      · have hev : ¬ (({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length)
            % 2 ≠ 0 := by rw [hlen]; exact ho
        rw [cSetTail_even _ _ hev, splitAt_mark h hm]
        have hgd : ({ c with marks := marksOf r } : CSt).stack.getD
            (({ c with marks := marksOf r } : CSt).stack.length - (l :: m' ++ r.flatten).length) .none = l := by
          rw [hlen]; show c.stack.getD _ _ = l; rw [hcs]; simp
        rw [hgd]
        dsimp only
        have hb : cSetitemsGo l c.heap p.stack.reverse = setitemsGo l p.heap p.stack.reverse := by
          rw [h.heap, setitemsGo_even l p.stack.reverse p.heap (by simp; omega)]
        rw [hb]
        exact sim_liftHeap _ _ _ hdr

theorem cDoSetitems_under (c : CSt) (x : Int) (hle : x ≤ cFence c) :
    ∃ e, (cDoSetitems x).run c = .error e := by
  obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) c
  refine ⟨e2, ?_⟩
  unfold cDoSetitems
  rw [cRun_get_bind, if_pos (Or.inr hle)]
  exact he2

theorem sim_setitem : HSim pyLoadSetitem cLoadSetitem := by
  intro p c h
  have hf := fence_eq h
  have hl := len_eq h
  unfold pyLoadSetitem cLoadSetitem
  rw [pyRun_bind, cRun_get_bind]
  match hs : p.stack with
  | v :: k :: d :: r =>
    rw [pyPop_ok hs]; simp only
    rw [pyRun_bind, pyPop_ok (p := { p with stack := k :: d :: r }) rfl]; simp only
    rw [pyRun_bind, pyTop_ok (p := { p with stack := d :: r }) rfl]; simp only
    rw [pyRun_get_bind]; simp only
    have hcs : c.stack = v :: k :: d :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
    have e1 : ((c.stack.length : Int) - 2) = ((c.stack.length - 2 : Nat) : Int) := by
      rw [hcs]; simp only [List.length_cons, List.length_append]; omega
    rw [e1]
    have h1 : cFence c < c.stack.length - 2 := by
      rw [hl, hf, hs]; simp only [List.length_cons, List.length_append]; omega
    rw [cDoSetitems_run c _ h1 (by omega)]
    have hev : ¬ (c.stack.length - (c.stack.length - 2)) % 2 ≠ 0 := by
      rw [hcs]; simp only [List.length_cons, List.length_append]
      rw [show r.length + p.metastack.flatten.length + 1 + 1 + 1 -
        (r.length + p.metastack.flatten.length + 1 + 1 + 1 - 2) = 2 by omega]
      decide
    rw [cSetTail_even _ _ hev]
    have hsp : splitAt c (c.stack.length - 2) = ([k, v], d :: (r ++ p.metastack.flatten)) := by
      unfold splitAt; rw [hcs]; simp
    have hgd : c.stack.getD (c.stack.length - (c.stack.length - 2)) .none = d := by rw [hcs]; simp
    rw [hsp, hgd]
    have hgo : cSetitemsGo d c.heap [k, v] = setItem p.heap d k v := by
      rw [h.heap]
      show (setItem p.heap d k v >>= fun a => cSetitemsGo d a []) = _
      cases setItem p.heap d k v <;> rfl
    rw [hgo]
    exact sim_liftHeap _ _ _ (h.withStack (d :: r) _ rfl)
  | [] =>
    obtain ⟨e, he⟩ := pyPop_err hs
    rw [he]
    exact dout_cerr (cDoSetitems_under c _ (by rw [hl, hf, hs]; simp only [List.length_nil]; omega)) ⟨e, rfl⟩
  | [v] =>
    rw [pyPop_ok hs]; simp only
    rw [pyRun_bind]
    obtain ⟨e, he⟩ := pyPop_err (p := { p with stack := [] }) rfl
    rw [he]
    exact dout_cerr (cDoSetitems_under c _ (by rw [hl, hf, hs]; simp only [List.length_cons, List.length_nil]; omega))
      ⟨e, rfl⟩
  | [v, k] =>
    rw [pyPop_ok hs]; simp only
    rw [pyRun_bind, pyPop_ok (p := { p with stack := [k] }) rfl]; simp only
    rw [pyRun_bind]
    obtain ⟨e, he⟩ := pyTop_err (p := { p with stack := [] }) rfl
    rw [he]
    exact dout_cerr (cDoSetitems_under c _ (by rw [hl, hf, hs]; simp only [List.length_cons, List.length_nil]; omega))
      ⟨e, rfl⟩

/-! ## DICT -/

theorem sim_dict : HSim pyLoadDict cLoadDict := by
  intro p c h
  unfold pyLoadDict cLoadDict
  rw [pyRun_bind, cRun_bind]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, he⟩ := pyPopMark_err hm
    obtain ⟨e2, he2⟩ := marker_err h hm
    rw [he, he2]; trivial
  | cons m r =>
    rw [pyPopMark_ok hm, marker_ok h hm]
    simp only
    have hdr := h.popMark hm
    have hcs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
    have hlen : c.stack.length - (m ++ r.flatten).length = p.stack.length := by
      rw [hcs, List.length_append]; omega
    rw [cRun_get_bind, pyRun_bind, pyRun_get]
    dsimp only
    by_cases ho : p.stack.length % 2 ≠ 0
    · have hodd : (c.stack.length - (m ++ r.flatten).length) % 2 ≠ 0 := by
        rw [hlen]; exact ho
      rw [if_pos hodd]
      obtain ⟨e, hpe⟩ := dictBuild_odd p.heap p.stack.reverse [] (by simp; omega)
      rw [pyRun_bind, pyLift_run, hpe]
      exact dout_cerr ⟨_, rfl⟩ ⟨_, rfl⟩
    · have hev : ¬ (c.stack.length - (m ++ r.flatten).length) % 2 ≠ 0 := by
        rw [hlen]; exact ho
      rw [if_neg hev, splitAt_mark h hm]
      simp only
      rw [pyRun_bind, pyLift_run]
      have hb : dictBuild p.heap [] p.stack.reverse = cDictBuild c.heap [] p.stack.reverse := by
        rw [h.heap, dictBuild_even p.heap p.stack.reverse [] (by simp; omega)]
      rw [hb]
      cases cDictBuild c.heap [] p.stack.reverse with
      | error e => trivial
      | ok kvs =>
        rw [cRun_bind, cLift_run]; dsimp only
        rw [cRun_modify_bind]
        exact sim_empty (.dict kvs) _ _ hdr

end PyLean.Pickle
